package com.mutablemaps.map

import stainless.annotation._
import stainless.collection._
// BEGIN uncomment for verification ------------------------------------------
import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.proof.check
// END uncomment for verification --------------------------------------------
// BEGIN imports for benchmarking -------------------------------------------
// import stainless.lang.{ghost => _, decreases => _, unfold => _, _}
// import com.stainless.OptimisedChecks.*
// import Predef.{assert => _, Ensuring => _, require => _}
// END imports for benchmarking ---------------------------------------------
import TupleListOps._
import LongTrieBits._
import SortedListLemmas._

/** A persistent map from `Long` keys, as a big-endian Patricia trie (Okasaki and Gill, "Fast Mergeable Integer
  * Maps"). A branch splits its keys on one bit: the keys of both children agree on the bits above it (the prefix),
  * the left child has the bit zero and the right child one. Its depth is at most 64, and it needs no rebalancing.
  *
  * The specification is `toList`, the strictly sorted list of its bindings, as in `ListLongMap`.
  */
sealed abstract class LongTrie[V]
case class Empty[V]() extends LongTrie[V]
case class Leaf[V](key: Long, value: V) extends LongTrie[V]
case class Branch[V](prefix: Long, mask: Long, left: LongTrie[V], right: LongTrie[V]) extends LongTrie[V]

object LongTrie {

  // ----------- Invariant and model ------------------------------------------

  /** Whether the child `c` of a branch on (p, m) belongs to its half `one`: its keys match the prefix `p`, and
    * have the bit `m` set exactly if `one`.
    */
  def childOk[V](c: LongTrie[V], p: Long, m: Long, one: Boolean): Boolean = c match {
    case Empty() => false
    case Leaf(k, _) => matchPrefix(k, p, m) && zero(k, m) != one
    case Branch(p2, m2, _, _) => above(m, m2) && matchPrefix(p2, p, m) && zero(p2, m) != one
  }

  def valid[V](t: LongTrie[V]): Boolean = {
    t match {
      case Empty() => true
      case Leaf(_, _) => true
      case Branch(p, m, l, r) =>
        isBit(m) && maskAbove(p, m) == p && childOk(l, p, m, false) && childOk(r, p, m, true) && valid(l) && valid(r)
    }
  }

  /** Whether the key `k` is in the block of the trie `t`, which holds all its keys. */
  def inBlock[V](k: Long, t: LongTrie[V]): Boolean = t match {
    case Empty() => false
    case Leaf(k2, _) => k == k2
    case Branch(p, m, _, _) => matchPrefix(k, p, m)
  }

  /** The child of a branch whose keys come first: the right one for the sign bit, whose keys are negative. */
  def lo[V](b: Branch[V]): LongTrie[V] = if (b.mask == Long.MinValue) b.right else b.left
  def hi[V](b: Branch[V]): LongTrie[V] = if (b.mask == Long.MinValue) b.left else b.right

  /** The bindings of `t`, in increasing order of their keys. */
  @ghost
  def toList[V](t: LongTrie[V]): List[(Long, V)] = {
    t match {
      case Empty() => Nil()
      case Leaf(k, v) => Cons((k, v), Nil())
      case b: Branch[V] => toList(lo(b)) ++ toList(hi(b))
    }
  }

  @ghost
  def minKey[V](t: LongTrie[V]): Long = {
    require(valid(t) && t != Empty[V]())
    t match {
      case Leaf(k, _) => k
      case b: Branch[V] => minKey(lo(b))
    }
  }

  @ghost
  def maxKey[V](t: LongTrie[V]): Long = {
    require(valid(t) && t != Empty[V]())
    t match {
      case Leaf(k, _) => k
      case b: Branch[V] => maxKey(hi(b))
    }
  }

  // ----------- Operations ---------------------------------------------------

  def get[V](t: LongTrie[V], k: Long): Option[V] = {
    require(valid(t))
    t match {
      case Empty() => None[V]()
      case Leaf(k2, v) => if (k == k2) Some(v) else None[V]()
      case b @ Branch(p, m, l, r) =>
        ghostExpr(lemmaShape(b))
        if (!matchPrefix(k, p, m)) {
          ghostExpr({
            lemmaOutside(b, k)
            if (k < minKey(b)) lemmaBelow(toList(b), k, toList(b).head._2)
            else lemmaAbove(toList(b), k, toList(b).head._2)
          })
          None[V]()
        } else {
          ghostExpr(lemmaSplit(b, k, toList(b).head._2))
          if (zero(k, m)) get(l, k) else get(r, k)
        }
    }
  }.ensuring(res => isStrictlySorted(toList(t)) && res == getValueByKey(toList(t), k))

  def contains[V](t: LongTrie[V], k: Long): Boolean = {
    require(valid(t))
    get(t, k).isDefined
  }

  /** A branch over the keys `k1` and `k2` (or blocks whose prefixes they are), on the first bit they differ in. */
  def join[V](k1: Long, t1: LongTrie[V], k2: Long, t2: LongTrie[V]): Branch[V] = {
    require(k1 != k2)
    val m = branchingBit(k1, k2)
    if (zero(k1, m)) Branch(maskAbove(k1, m), m, t1, t2) else Branch(maskAbove(k1, m), m, t2, t1)
  }

  def updated[V](t: LongTrie[V], k: Long, v: V): LongTrie[V] = {
    require(valid(t))
    t match {
      case Empty() => Leaf(k, v)
      case Leaf(k2, _) =>
        if (k == k2) Leaf(k, v)
        else {
          ghostExpr(lemmaJoinNew(t, k, v))
          join(k, Leaf(k, v), k2, t)
        }
      case b @ Branch(p, m, l, r) =>
        if (!matchPrefix(k, p, m)) {
          ghostExpr(lemmaJoinNew(t, k, v))
          join(k, Leaf(k, v), p, t)
        } else if (zero(k, m)) {
          val l2 = updated(l, k, v)
          ghostExpr({
            lemmaUpdatedChild(l, l2, k, p, m, false)
            lemmaShape(b)
            lemmaSplit(b, k, v)
          })
          Branch(p, m, l2, r)
        } else {
          val r2 = updated(r, k, v)
          ghostExpr({
            lemmaUpdatedChild(r, r2, k, p, m, true)
            lemmaShape(b)
            lemmaSplit(b, k, v)
          })
          Branch(p, m, l, r2)
        }
    }
  }.ensuring(res =>
    valid(res) && res != Empty[V]() && updatedTop(t, k, res) && isStrictlySorted(toList(t)) &&
    toList(res) == insertStrictlySorted(toList(t), k, v))

  def removed[V](t: LongTrie[V], k: Long): LongTrie[V] = {
    require(valid(t))
    t match {
      case Empty() => t
      case Leaf(k2, v) =>
        if (k == k2) Empty[V]()
        else {
          ghostExpr(if (k < k2) lemmaBelow(toList(t), k, v) else lemmaAbove(toList(t), k, v))
          t
        }
      case b @ Branch(p, m, l, r) =>
        ghostExpr(lemmaShape(b))
        if (!matchPrefix(k, p, m)) {
          ghostExpr({
            lemmaOutside(b, k)
            if (k < minKey(b)) lemmaBelow(toList(b), k, toList(b).head._2)
            else lemmaAbove(toList(b), k, toList(b).head._2)
          })
          t
        } else if (zero(k, m)) {
          val l2 = removed(l, k)
          ghostExpr(lemmaSplit(b, k, toList(b).head._2))
          l2 match {
            case Empty() =>
              ghostExpr(ListSpecs.rightUnitAppend(toList(r)))
              r
            case _ =>
              ghostExpr(lemmaRemovedChild(l, l2, p, m, false))
              Branch(p, m, l2, r)
          }
        } else {
          val r2 = removed(r, k)
          ghostExpr(lemmaSplit(b, k, toList(b).head._2))
          r2 match {
            case Empty() =>
              ghostExpr(ListSpecs.rightUnitAppend(toList(l)))
              l
            case _ =>
              ghostExpr(lemmaRemovedChild(r, r2, p, m, true))
              Branch(p, m, l, r2)
          }
        }
    }
  }.ensuring(res =>
    valid(res) && removedTop(t, res) && isStrictlySorted(toList(t)) &&
    toList(res) == removeStrictlySorted(toList(t), k))

  // ----------- Lemmas ---------------------------------------------------------

  /** The keys of a child are in its half of the parent's block. */
  @ghost
  def lemmaChild[V](a: Long, c: LongTrie[V], p: Long, m: Long, one: Boolean): Unit = {
    require(isBit(m) && valid(c) && childOk(c, p, m, one) && inBlock(a, c))
    c match {
      case Branch(p2, m2, _, _) => lemmaNested(a, p, m, p2, m2)
      case _ => ()
    }
  }.ensuring(_ => matchPrefix(a, p, m) && zero(a, m) != one)

  /** A grandchild belongs to the same half as its parent. */
  @ghost
  def lemmaChildTrans[V](c: LongTrie[V], p2: Long, m2: Long, one2: Boolean, p: Long, m: Long, one: Boolean): Unit = {
    require(isBit(m) && isBit(m2) && maskAbove(p2, m2) == p2 && above(m, m2) && matchPrefix(p2, p, m) && zero(p2, m) != one)
    require(valid(c) && childOk(c, p2, m2, one2))
    c match {
      case Leaf(k3, _) => lemmaNested(k3, p, m, p2, m2)
      case Branch(p3, m3, _, _) =>
        lemmaAboveTrans(m, m2, m3)
        lemmaNested(p3, p, m, p2, m2)
    }
  }.ensuring(_ => childOk(c, p, m, one))

  @ghost
  def lemmaShape[V](t: LongTrie[V]): Unit = {
    require(valid(t) && t != Empty[V]())
    t match {
      case Leaf(_, _) => ()
      case b @ Branch(p, m, l, r) =>
        val one = m == Long.MinValue
        lemmaShape(lo(b))
        lemmaShape(hi(b))
        lemmaChild(minKey(lo(b)), lo(b), p, m, one)
        lemmaChild(maxKey(lo(b)), lo(b), p, m, one)
        lemmaChild(minKey(hi(b)), hi(b), p, m, !one)
        lemmaChild(maxKey(hi(b)), hi(b), p, m, !one)
        lemmaHalvesOrdered(maxKey(lo(b)), minKey(hi(b)), p, m)
        lemmaConcatSorted(toList(lo(b)), toList(hi(b)))
        lemmaConcatHead(toList(lo(b)), toList(hi(b)))
        lemmaConcatLast(toList(lo(b)), toList(hi(b)))
    }
  }.ensuring(_ =>
    toList(t).nonEmpty && isStrictlySorted(toList(t)) &&
    toList(t).head._1 == minKey(t) && toList(t).last._1 == maxKey(t) &&
    inBlock(minKey(t), t) && inBlock(maxKey(t), t))

  @ghost
  def lemmaSorted[V](t: LongTrie[V]): Unit = {
    require(valid(t))
    t match {
      case Empty() => ()
      case _ => lemmaShape(t)
    }
  }.ensuring(_ => isStrictlySorted(toList(t)))

  /** The representative of a block: the key of a leaf, the prefix of a branch. */
  def rep[V](t: LongTrie[V]): Long = {
    require(t != Empty[V]())
    t match {
      case Leaf(k, _) => k
      case Branch(p, _, _, _) => p
    }
  }

  /** A key outside the block of `t` is below or above all its keys, as its bit at the branching bit with the
    * block says.
    */
  @ghost
  def lemmaOutside[V](t: LongTrie[V], k: Long): Unit = {
    require(valid(t) && t != Empty[V]() && !inBlock(k, t))
    lemmaShape(t)
    t match {
      case Leaf(k2, _) =>
        val m2 = branchingBit(k, k2)
        lemmaOwnPrefix(k, m2)
        if (firstHalf(k, m2)) lemmaHalvesOrdered(k, k2, maskAbove(k, m2), m2)
        else lemmaHalvesOrdered(k2, k, maskAbove(k, m2), m2)
      case Branch(p, m, _, _) =>
        lemmaOwnPrefix(p, m)
        val m2 = branchingBit(k, p)
        lemmaOwnPrefix(k, m2)
        lemmaJoin(minKey(t), p, m, k)
        lemmaJoin(maxKey(t), p, m, k)
        if (firstHalf(k, m2)) lemmaHalvesOrdered(k, minKey(t), maskAbove(k, m2), m2)
        else lemmaHalvesOrdered(maxKey(t), k, maskAbove(k, m2), m2)
    }
  }.ensuring(_ => k != rep(t) && {
    val m2 = branchingBit(k, rep(t))
    (firstHalf(k, m2) ==> k < minKey(t)) && (!firstHalf(k, m2) ==> maxKey(t) < k)
  })

  /** A key in the block of a branch concerns only the child of its half. */
  @ghost
  def lemmaSplit[V](b: Branch[V], k: Long, v: V): Unit = {
    require(valid(b) && matchPrefix(k, b.prefix, b.mask))
    val one = b.mask == Long.MinValue
    lemmaShape(b)
    lemmaShape(lo(b))
    lemmaShape(hi(b))
    if (firstHalf(k, b.mask)) {
      lemmaChild(minKey(hi(b)), hi(b), b.prefix, b.mask, !one)
      lemmaHalvesOrdered(k, minKey(hi(b)), b.prefix, b.mask)
      lemmaLo(toList(lo(b)), toList(hi(b)), k, v)
    } else {
      lemmaChild(maxKey(lo(b)), lo(b), b.prefix, b.mask, one)
      lemmaHalvesOrdered(maxKey(lo(b)), k, b.prefix, b.mask)
      lemmaHi(toList(lo(b)), toList(hi(b)), k, v)
    }
  }.ensuring(_ => {
    val l1 = toList(lo(b))
    val l2 = toList(hi(b))
    isStrictlySorted(l1) && isStrictlySorted(l2) && isStrictlySorted(l1 ++ l2) && (
      if (firstHalf(k, b.mask))
        getValueByKey(l1 ++ l2, k) == getValueByKey(l1, k) &&
        removeStrictlySorted(l1 ++ l2, k) == removeStrictlySorted(l1, k) ++ l2 &&
        insertStrictlySorted(l1 ++ l2, k, v) == insertStrictlySorted(l1, k, v) ++ l2
      else
        getValueByKey(l1 ++ l2, k) == getValueByKey(l2, k) &&
        removeStrictlySorted(l1 ++ l2, k) == l1 ++ removeStrictlySorted(l2, k) &&
        insertStrictlySorted(l1 ++ l2, k, v) == l1 ++ insertStrictlySorted(l2, k, v)
    )
  })

  /** Joining a new key outside the block of `t` makes a valid branch, whose bindings are those of `t` plus it. */
  @ghost
  def lemmaJoinNew[V](t: LongTrie[V], k: Long, v: V): Unit = {
    require(valid(t) && t != Empty[V]() && !inBlock(k, t))
    lemmaOutside(t, k)
    lemmaShape(t)
    val m2 = branchingBit(k, rep(t))
    lemmaOwnPrefix(k, m2)
    t match {
      case Branch(p, m, _, _) =>
        lemmaOwnPrefix(p, m)
        lemmaJoin(p, p, m, k)
      case _ => ()
    }
    if (firstHalf(k, m2)) lemmaBelow(toList(t), k, v)
    else lemmaAbove(toList(t), k, v)
  }.ensuring(_ => {
    val res = join(k, Leaf(k, v), rep(t), t)
    valid(res) && isStrictlySorted(toList(t)) && toList(res) == insertStrictlySorted(toList(t), k, v)
  })

  /** The top of the trie that `updated(t, k, _)` returns, which is all the parent of `t` depends on. */
  @ghost
  def updatedTop[V](t: LongTrie[V], k: Long, res: LongTrie[V]): Boolean = t match {
    case Empty() => true
    case Leaf(k2, _) =>
      if (k == k2) res match { case Leaf(k3, _) => k3 == k; case _ => false }
      else res match {
        case Branch(p3, m3, _, _) => m3 == branchingBit(k, k2) && p3 == maskAbove(k, m3)
        case _ => false
      }
    case Branch(p, m, _, _) =>
      if (matchPrefix(k, p, m)) res match { case Branch(p3, m3, _, _) => p3 == p && m3 == m; case _ => false }
      else k != p && (res match {
        case Branch(p3, m3, _, _) => m3 == branchingBit(k, p) && p3 == maskAbove(k, m3)
        case _ => false
      })
  }

  /** The trie that `removed(t, _)` returns is empty, `t`, a branch on the same bit, or one of its children. */
  @ghost
  def removedTop[V](t: LongTrie[V], res: LongTrie[V]): Boolean = t match {
    case Empty() => res == Empty[V]()
    case Leaf(_, _) => res == Empty[V]() || res == t
    case Branch(p, m, l, r) =>
      res == l || res == r || (res match { case Branch(p3, m3, _, _) => p3 == p && m3 == m; case _ => false })
  }

  @ghost
  def lemmaUpdatedChild[V](c: LongTrie[V], res: LongTrie[V], k: Long, p: Long, m: Long, one: Boolean): Unit = {
    require(isBit(m) && valid(c) && childOk(c, p, m, one) && matchPrefix(k, p, m) && zero(k, m) != one)
    require(updatedTop(c, k, res))
    c match {
      case Leaf(k2, _) =>
        if (k != k2) lemmaJoinInside(k, k2, p, m)
      case Branch(p2, m2, _, _) =>
        if (!matchPrefix(k, p2, m2)) {
          lemmaOwnPrefix(p2, m2)
          lemmaJoinInside(k, p2, p, m)
        }
    }
  }.ensuring(_ => childOk(res, p, m, one))

  @ghost
  def lemmaRemovedChild[V](c: LongTrie[V], res: LongTrie[V], p: Long, m: Long, one: Boolean): Unit = {
    require(isBit(m) && valid(c) && childOk(c, p, m, one) && res != Empty[V]() && removedTop(c, res))
    c match {
      case Branch(p2, m2, l, r) =>
        if (res == r) lemmaChildTrans(r, p2, m2, true, p, m, one)
        else if (res == l) lemmaChildTrans(l, p2, m2, false, p, m, one)
      case _ => ()
    }
  }.ensuring(_ => childOk(res, p, m, one))
}
