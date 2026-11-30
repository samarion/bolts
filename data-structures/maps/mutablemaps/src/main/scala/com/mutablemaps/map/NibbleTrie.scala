package com.mutablemaps.map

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
import stainless.annotation._
import stainless.collection._
import TupleListOps._
import NibbleBits._
import SortedListLemmas._

/** A persistent map from `Long` keys, as a trie that reads the keys 4 bits at a time from the top (see
  * `NibbleBits`), with 16 children per node and no path compression. A leaf holds the only key of its position,
  * at any depth. On keys spread by a good hash, its depth is about log16 of its size: 5 for a million keys.
  *
  * The specification is `toList`, the strictly sorted list of its bindings, as in `ListLongMap`.
  */
sealed abstract class NTrie[B] {
  def isEmpty: Boolean = this match {
    case NEmpty() => true
    case _ => false
  }
}
case class NEmpty[B]() extends NTrie[B]
case class NLeaf[B](key: Long, value: B) extends NTrie[B]
case class NNode[B](c0: NTrie[B], c1: NTrie[B], c2: NTrie[B], c3: NTrie[B], c4: NTrie[B], c5: NTrie[B], c6: NTrie[B], c7: NTrie[B], c8: NTrie[B], c9: NTrie[B], c10: NTrie[B], c11: NTrie[B], c12: NTrie[B], c13: NTrie[B], c14: NTrie[B], c15: NTrie[B]) extends NTrie[B]

object NTrie {

  // ----------- Nodes as arrays of 16 children --------------------------------

  def child[B](n: NNode[B], i: Long): NTrie[B] = {
    require(0L <= i && i < 16L)
    i.toInt match {
      case 0 => n.c0
      case 1 => n.c1
      case 2 => n.c2
      case 3 => n.c3
      case 4 => n.c4
      case 5 => n.c5
      case 6 => n.c6
      case 7 => n.c7
      case 8 => n.c8
      case 9 => n.c9
      case 10 => n.c10
      case 11 => n.c11
      case 12 => n.c12
      case 13 => n.c13
      case 14 => n.c14
      case _ => n.c15
    }
  }

  def withChild[B](n: NNode[B], i: Long, c: NTrie[B]): NNode[B] = {
    require(0L <= i && i < 16L)
    i.toInt match {
      case 0 => NNode(c, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 1 => NNode(n.c0, c, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 2 => NNode(n.c0, n.c1, c, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 3 => NNode(n.c0, n.c1, n.c2, c, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 4 => NNode(n.c0, n.c1, n.c2, n.c3, c, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 5 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, c, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 6 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, c, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 7 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, c, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 8 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, c, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 9 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, c, n.c10, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 10 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, c, n.c11, n.c12, n.c13, n.c14, n.c15)
      case 11 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, c, n.c12, n.c13, n.c14, n.c15)
      case 12 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, c, n.c13, n.c14, n.c15)
      case 13 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, c, n.c14, n.c15)
      case 14 => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, c, n.c15)
      case _ => NNode(n.c0, n.c1, n.c2, n.c3, n.c4, n.c5, n.c6, n.c7, n.c8, n.c9, n.c10, n.c11, n.c12, n.c13, n.c14, c)
    }
  }

  def emptyNode[B]: NNode[B] = {
    val e = NEmpty[B]()
    NNode(e, e, e, e, e, e, e, e, e, e, e, e, e, e, e, e)
  }

  def isEmptyNode[B](n: NNode[B]): Boolean = n.c0.isEmpty && n.c1.isEmpty && n.c2.isEmpty && n.c3.isEmpty && n.c4.isEmpty && n.c5.isEmpty && n.c6.isEmpty && n.c7.isEmpty && n.c8.isEmpty && n.c9.isEmpty && n.c10.isEmpty && n.c11.isEmpty && n.c12.isEmpty && n.c13.isEmpty && n.c14.isEmpty && n.c15.isEmpty

  @ghost
  def lemmaWithChild[B](n: NNode[B], i: Long, c: NTrie[B], j: Long): Unit = {
    require(0L <= i && i < 16L && 0L <= j && j < 16L)
  }.ensuring(_ => child(withChild(n, i, c), j) == (if (i == j) c else child(n, j)))

  // ----------- Invariant and model -----------------------------------------

  /** Whether `t` holds keys of the position (pre, s) only, at the positions they belong to. */
  def valid[B](t: NTrie[B], pre: Long, s: Long): Boolean = {
    require(validPos(s))
    decreases(s + 4L)
    t match {
      case NEmpty() => true
      case NLeaf(k, _) => inPos(k, pre, s)
      case n: NNode[B] => validShift(s) &&
        valid(n.c0, childPre(pre, 0L, s), s - 4L) &&
        valid(n.c1, childPre(pre, 1L, s), s - 4L) &&
        valid(n.c2, childPre(pre, 2L, s), s - 4L) &&
        valid(n.c3, childPre(pre, 3L, s), s - 4L) &&
        valid(n.c4, childPre(pre, 4L, s), s - 4L) &&
        valid(n.c5, childPre(pre, 5L, s), s - 4L) &&
        valid(n.c6, childPre(pre, 6L, s), s - 4L) &&
        valid(n.c7, childPre(pre, 7L, s), s - 4L) &&
        valid(n.c8, childPre(pre, 8L, s), s - 4L) &&
        valid(n.c9, childPre(pre, 9L, s), s - 4L) &&
        valid(n.c10, childPre(pre, 10L, s), s - 4L) &&
        valid(n.c11, childPre(pre, 11L, s), s - 4L) &&
        valid(n.c12, childPre(pre, 12L, s), s - 4L) &&
        valid(n.c13, childPre(pre, 13L, s), s - 4L) &&
        valid(n.c14, childPre(pre, 14L, s), s - 4L) &&
        valid(n.c15, childPre(pre, 15L, s), s - 4L)
    }
  }

  @ghost
  def toList[B](t: NTrie[B]): List[(Long, B)] = {
    t match {
      case NEmpty() => Nil[(Long, B)]()
      case NLeaf(k, v) => Cons((k, v), Nil[(Long, B)]())
      case n: NNode[B] => toList(n.c0) ++ (toList(n.c1) ++ (toList(n.c2) ++ (toList(n.c3) ++ (toList(n.c4) ++ (toList(n.c5) ++ (toList(n.c6) ++ (toList(n.c7) ++ (toList(n.c8) ++ (toList(n.c9) ++ (toList(n.c10) ++ (toList(n.c11) ++ (toList(n.c12) ++ (toList(n.c13) ++ (toList(n.c14) ++ (toList(n.c15))))))))))))))))
    }
  }

  /** The bindings of the children `i` to 15 of `n`. */
  @ghost
  def restFrom[B](n: NNode[B], i: Long): List[(Long, B)] = {
    require(0L <= i && i < 16L)
    decreases(16L - i)
    if (i == 15L) toList(child(n, 15L)) else toList(child(n, i)) ++ restFrom(n, i + 1L)
  }

  @ghost
  def lemmaToListRest[B](n: NNode[B]): Unit = {
    val r15 = toList(n.c15)
    check(restFrom(n, 15L) == r15)
    val r14 = toList(n.c14) ++ r15
    check(restFrom(n, 14L) == r14)
    val r13 = toList(n.c13) ++ r14
    check(restFrom(n, 13L) == r13)
    val r12 = toList(n.c12) ++ r13
    check(restFrom(n, 12L) == r12)
    val r11 = toList(n.c11) ++ r12
    check(restFrom(n, 11L) == r11)
    val r10 = toList(n.c10) ++ r11
    check(restFrom(n, 10L) == r10)
    val r9 = toList(n.c9) ++ r10
    check(restFrom(n, 9L) == r9)
    val r8 = toList(n.c8) ++ r9
    check(restFrom(n, 8L) == r8)
    val r7 = toList(n.c7) ++ r8
    check(restFrom(n, 7L) == r7)
    val r6 = toList(n.c6) ++ r7
    check(restFrom(n, 6L) == r6)
    val r5 = toList(n.c5) ++ r6
    check(restFrom(n, 5L) == r5)
    val r4 = toList(n.c4) ++ r5
    check(restFrom(n, 4L) == r4)
    val r3 = toList(n.c3) ++ r4
    check(restFrom(n, 3L) == r3)
    val r2 = toList(n.c2) ++ r3
    check(restFrom(n, 2L) == r2)
    val r1 = toList(n.c1) ++ r2
    check(restFrom(n, 1L) == r1)
    val r0 = toList(n.c0) ++ r1
    check(restFrom(n, 0L) == r0)
    check(toList(n) == r0)
  }.ensuring(_ => toList(n) == restFrom(n, 0L))

  /** The bindings of a node whose only child is `c`. */
  @ghost
  def lemmaRestSingle[B](c: NTrie[B], i: Long, j: Long): Unit = {
    require(0L <= i && i < 16L && 0L <= j && j < 16L)
    decreases(16L - j)
    lemmaWithChild(emptyNode[B], i, c, j)
    if (j < 15L) {
      lemmaRestSingle(c, i, j + 1L)
      if (j == i) ListSpecs.rightUnitAppend(toList(c))
    }
  }.ensuring(_ => restFrom(withChild(emptyNode[B], i, c), j) == (if (j <= i) toList(c) else Nil[(Long, B)]()))

  @ghost
  def lemmaEmptyNode[B](n: NNode[B]): Unit = {
    require(isEmptyNode(n))
  }.ensuring(_ => toList(n) == Nil[(Long, B)]())

  // ----------- Shape: sorted, and within the position -----------------------

  @ghost
  def shapeOk[B](l: List[(Long, B)], pre: Long, s: Long): Boolean = {
    require(validPos(s))
    isStrictlySorted(l) && (l.isEmpty || (inPos(l.head._1, pre, s) && inPos(l.last._1, pre, s)))
  }

  @ghost
  def childrenShaped[B](n: NNode[B], pre: Long, s: Long): Boolean = {
    require(validShift(s))
    shapeOk(toList(n.c0), childPre(pre, 0L, s), s - 4L) &&
    shapeOk(toList(n.c1), childPre(pre, 1L, s), s - 4L) &&
    shapeOk(toList(n.c2), childPre(pre, 2L, s), s - 4L) &&
    shapeOk(toList(n.c3), childPre(pre, 3L, s), s - 4L) &&
    shapeOk(toList(n.c4), childPre(pre, 4L, s), s - 4L) &&
    shapeOk(toList(n.c5), childPre(pre, 5L, s), s - 4L) &&
    shapeOk(toList(n.c6), childPre(pre, 6L, s), s - 4L) &&
    shapeOk(toList(n.c7), childPre(pre, 7L, s), s - 4L) &&
    shapeOk(toList(n.c8), childPre(pre, 8L, s), s - 4L) &&
    shapeOk(toList(n.c9), childPre(pre, 9L, s), s - 4L) &&
    shapeOk(toList(n.c10), childPre(pre, 10L, s), s - 4L) &&
    shapeOk(toList(n.c11), childPre(pre, 11L, s), s - 4L) &&
    shapeOk(toList(n.c12), childPre(pre, 12L, s), s - 4L) &&
    shapeOk(toList(n.c13), childPre(pre, 13L, s), s - 4L) &&
    shapeOk(toList(n.c14), childPre(pre, 14L, s), s - 4L) &&
    shapeOk(toList(n.c15), childPre(pre, 15L, s), s - 4L)
  }

  @ghost
  def lemmaChildShaped[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && childrenShaped(n, pre, s) && 0L <= i && i < 16L)
  }.ensuring(_ => shapeOk(toList(child(n, i)), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaValidChild[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && valid(n, pre, s) && 0L <= i && i < 16L)
  }.ensuring(_ => valid(child(n, i), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaValidWithChild[B](n: NNode[B], pre: Long, s: Long, i: Long, c: NTrie[B]): Unit = {
    require(validShift(s) && valid(n, pre, s) && 0L <= i && i < 16L && valid(c, childPre(pre, i, s), s - 4L))
  }.ensuring(_ => valid(withChild(n, i, c), pre, s))

  @ghost
  def lemmaValidEmptyNode[B](pre: Long, s: Long): Unit = {
    require(validShift(s))
  }.ensuring(_ => valid(emptyNode[B], pre, s))

  @ghost
  def restOk[B](n: NNode[B], pre: Long, s: Long, i: Long): Boolean = {
    require(validShift(s) && 0L <= i && i < 16L)
    val r = restFrom(n, i)
    isStrictlySorted(r) && (r.isEmpty || (inPos(r.head._1, pre, s) && i <= idx(r.head._1, s) && inPos(r.last._1, pre, s)))
  }

  @ghost
  def lemmaRest[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && 0L <= i && i < 16L)
    decreases(16L - i)
    lemmaChildShaped(n, pre, s, i)
    val c = toList(child(n, i))
    if (c.nonEmpty) {
      lemmaFromChild(c.head._1, pre, s, i)
      lemmaFromChild(c.last._1, pre, s, i)
    }
    if (i < 15L) {
      lemmaRest(n, pre, s, i + 1L)
      val r = restFrom(n, i + 1L)
      if (c.nonEmpty && r.nonEmpty) {
        lemmaOrdered(c.last._1, r.head._1, pre, s)
        lemmaConcatHead(c, r)
      }
      lemmaConcatSorted(c, r)
      if (r.nonEmpty) lemmaConcatLast(c, r)
      else ListSpecs.rightUnitAppend(c)
    }
  }.ensuring(_ => restOk(n, pre, s, i))

  @ghost
  def lemmaShape[B](t: NTrie[B], pre: Long, s: Long): Unit = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s))
    decreases(s + 4L)
    t match {
      case NEmpty() => ()
      case NLeaf(_, _) => ()
      case n: NNode[B] =>
        lemmaChildAligned(pre, s, 0L)
        lemmaShape(n.c0, childPre(pre, 0L, s), s - 4L)
        lemmaChildAligned(pre, s, 1L)
        lemmaShape(n.c1, childPre(pre, 1L, s), s - 4L)
        lemmaChildAligned(pre, s, 2L)
        lemmaShape(n.c2, childPre(pre, 2L, s), s - 4L)
        lemmaChildAligned(pre, s, 3L)
        lemmaShape(n.c3, childPre(pre, 3L, s), s - 4L)
        lemmaChildAligned(pre, s, 4L)
        lemmaShape(n.c4, childPre(pre, 4L, s), s - 4L)
        lemmaChildAligned(pre, s, 5L)
        lemmaShape(n.c5, childPre(pre, 5L, s), s - 4L)
        lemmaChildAligned(pre, s, 6L)
        lemmaShape(n.c6, childPre(pre, 6L, s), s - 4L)
        lemmaChildAligned(pre, s, 7L)
        lemmaShape(n.c7, childPre(pre, 7L, s), s - 4L)
        lemmaChildAligned(pre, s, 8L)
        lemmaShape(n.c8, childPre(pre, 8L, s), s - 4L)
        lemmaChildAligned(pre, s, 9L)
        lemmaShape(n.c9, childPre(pre, 9L, s), s - 4L)
        lemmaChildAligned(pre, s, 10L)
        lemmaShape(n.c10, childPre(pre, 10L, s), s - 4L)
        lemmaChildAligned(pre, s, 11L)
        lemmaShape(n.c11, childPre(pre, 11L, s), s - 4L)
        lemmaChildAligned(pre, s, 12L)
        lemmaShape(n.c12, childPre(pre, 12L, s), s - 4L)
        lemmaChildAligned(pre, s, 13L)
        lemmaShape(n.c13, childPre(pre, 13L, s), s - 4L)
        lemmaChildAligned(pre, s, 14L)
        lemmaShape(n.c14, childPre(pre, 14L, s), s - 4L)
        lemmaChildAligned(pre, s, 15L)
        lemmaShape(n.c15, childPre(pre, 15L, s), s - 4L)
        check(childrenShaped(n, pre, s))
        lemmaRest(n, pre, s, 0L)
        lemmaToListRest(n)
    }
  }.ensuring(_ => shapeOk(toList(t), pre, s) && (t match {
    case n: NNode[B] => childrenShaped(n, pre, s)
    case _ => true
  }))

  // ----------- Lookup, insertion and removal in the children of a node --------

  @ghost
  def lemmaGetRest[B](n: NNode[B], pre: Long, s: Long, k: Long, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    decreases(16L - j)
    val i = idx(k, s)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j))
    if (j < i) {
      lemmaGetRest(n, pre, s, k, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHiGR(c, restFrom(n, j + 1L), k)
      }
    } else if (j < 15L) {
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLoGR(c, r, k)
      } else ListSpecs.rightUnitAppend(c)
    }
  }.ensuring(_ => getValueByKey(restFrom(n, j), k) == getValueByKey(toList(child(n, idx(k, s))), k))

  /** The children after the changed one are unchanged. */
  @ghost
  def lemmaRestSame[B](n: NNode[B], i: Long, c: NTrie[B], j: Long): Unit = {
    require(0L <= i && i < j && j < 16L)
    decreases(16L - j)
    lemmaWithChild(n, i, c, j)
    if (j < 15L) lemmaRestSame(n, i, c, j + 1L)
  }.ensuring(_ => restFrom(withChild(n, i, c), j) == restFrom(n, j))

  @ghost
  def lemmaUpdRest[B](n: NNode[B], c2: NTrie[B], pre: Long, s: Long, k: Long, v: B, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    require(isStrictlySorted(toList(child(n, idx(k, s)))) &&
      toList(c2) == insertStrictlySorted(toList(child(n, idx(k, s))), k, v))
    decreases(16L - j)
    val i = idx(k, s)
    val n2 = withChild(n, i, c2)
    lemmaWithChild(n, i, c2, j)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j))
    if (j < i) {
      lemmaUpdRest(n, c2, pre, s, k, v, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHi(c, restFrom(n, j + 1L), k, v)
      }
    } else if (j < 15L) {
      lemmaRestSame(n, i, c2, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLo(c, r, k, v)
      } else {
        ListSpecs.rightUnitAppend(c)
        ListSpecs.rightUnitAppend(toList(c2))
      }
    }
  }.ensuring(_ => isStrictlySorted(restFrom(n, j)) &&
    restFrom(withChild(n, idx(k, s), c2), j) == insertStrictlySorted(restFrom(n, j), k, v))

  @ghost
  def lemmaRemRest[B](n: NNode[B], c2: NTrie[B], pre: Long, s: Long, k: Long, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    require(isStrictlySorted(toList(child(n, idx(k, s)))) &&
      toList(c2) == removeStrictlySorted(toList(child(n, idx(k, s))), k))
    decreases(16L - j)
    val i = idx(k, s)
    val n2 = withChild(n, i, c2)
    lemmaWithChild(n, i, c2, j)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j))
    if (j < i) {
      lemmaRemRest(n, c2, pre, s, k, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHiGR(c, restFrom(n, j + 1L), k)
      }
    } else if (j < 15L) {
      lemmaRestSame(n, i, c2, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLoGR(c, r, k)
      } else {
        ListSpecs.rightUnitAppend(c)
        ListSpecs.rightUnitAppend(toList(c2))
      }
    }
  }.ensuring(_ => isStrictlySorted(restFrom(n, j)) &&
    restFrom(withChild(n, idx(k, s), c2), j) == removeStrictlySorted(restFrom(n, j), k))

  // ----------- Operations at a position ---------------------------------------

  def getAt[B](t: NTrie[B], k: Long, @ghost pre: Long, s: Long): Option[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() => None[B]()
      case NLeaf(k2, v) => if (k == k2) Some(v) else None[B]()
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
          lemmaGetRest(n, pre, s, k, 0L)
          lemmaToListRest(n)
        })
        getAt(child(n, i), k, childPre(pre, i, s), s - 4L)
    }
  }.ensuring(res => isStrictlySorted(toList(t)) && res == getValueByKey(toList(t), k))

  /** A node at (pre, s) over two different keys of the position. */
  def split[B](k1: Long, v1: B, k2: Long, v2: B, @ghost pre: Long, s: Long): NNode[B] = {
    require(validShift(s) && aligned(pre, s) && inPos(k1, pre, s) && inPos(k2, pre, s) && k1 != k2)
    decreases(s)
    val i1 = idx(k1, s)
    val i2 = idx(k2, s)
    ghostExpr({
      lemmaToChild(k1, pre, s)
      lemmaToChild(k2, pre, s)
      lemmaValidEmptyNode[B](pre, s)
      if (s == 0L) lemmaLastLevel(k1, k2, pre)
    })
    if (i1 == i2) {
      val m = split(k1, v1, k2, v2, childPre(pre, i1, s), s - 4L)
      val res = withChild(emptyNode[B], i1, m)
      ghostExpr({
        lemmaValidWithChild(emptyNode[B], pre, s, i1, m)
        lemmaToListRest(res)
        lemmaRestSingle(m, i1, 0L)
      })
      res
    } else {
      val l1 = NLeaf(k1, v1)
      val l2 = NLeaf(k2, v2)
      val m = withChild(emptyNode[B], i2, l2)
      val res = withChild(m, i1, l1)
      ghostExpr({
        lemmaValidWithChild(emptyNode[B], pre, s, i2, l2)
        lemmaValidWithChild(m, pre, s, i1, l1)
        lemmaToListRest(m)
        lemmaRestSingle(l2, i2, 0L)
        lemmaWithChild(emptyNode[B], i2, l2, i1)
        lemmaShape(m, pre, s)
        lemmaUpdRest(m, l1, pre, s, k1, v1, 0L)
        lemmaToListRest(res)
      })
      res
    }
  }.ensuring(res => valid(res, pre, s) &&
    toList(res) == insertStrictlySorted(Cons((k2, v2), Nil[(Long, B)]()), k1, v1))

  def updatedAt[B](t: NTrie[B], k: Long, v: B, @ghost pre: Long, s: Long): NTrie[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() => NLeaf(k, v)
      case NLeaf(k2, v2) =>
        if (k == k2) NLeaf(k, v)
        else split(k, v, k2, v2, pre, s)
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
        })
        val c2 = updatedAt(child(n, i), k, v, childPre(pre, i, s), s - 4L)
        val res = withChild(n, i, c2)
        ghostExpr({
          lemmaValidWithChild(n, pre, s, i, c2)
          lemmaChildShaped(n, pre, s, i)
          lemmaUpdRest(n, c2, pre, s, k, v, 0L)
          lemmaToListRest(n)
          lemmaToListRest(res)
        })
        res
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t)) &&
    toList(res) == insertStrictlySorted(toList(t), k, v))

  def removedAt[B](t: NTrie[B], k: Long, @ghost pre: Long, s: Long): NTrie[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() => t
      case NLeaf(k2, _) => if (k == k2) NEmpty[B]() else t
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
        })
        val c2 = removedAt(child(n, i), k, childPre(pre, i, s), s - 4L)
        val n2 = withChild(n, i, c2)
        ghostExpr({
          lemmaValidWithChild(n, pre, s, i, c2)
          lemmaChildShaped(n, pre, s, i)
          lemmaRemRest(n, c2, pre, s, k, 0L)
          lemmaToListRest(n)
          lemmaToListRest(n2)
        })
        if (c2.isEmpty && isEmptyNode(n2)) {
          ghostExpr(lemmaEmptyNode(n2))
          NEmpty[B]()
        } else n2
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t)) &&
    toList(res) == removeStrictlySorted(toList(t), k))

  /** The trie where the binding of `k` is set to `f` of its current value, or removed where `f` gives `None`. */
  @ghost
  def modifiedList[B](l: List[(Long, B)], k: Long, f: Option[B] => Option[B]): List[(Long, B)] = {
    require(isStrictlySorted(l))
    f(getValueByKey(l, k)) match {
      case Some(b) => insertStrictlySorted(l, k, b)
      case None() => removeStrictlySorted(l, k)
    }
  }

  /** As `updatedAt` and `removedAt`, in one pass for a change that depends on the current value. */
  def modifiedAt[B](t: NTrie[B], k: Long, f: Option[B] => Option[B], @ghost pre: Long, s: Long): NTrie[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() =>
        f(None[B]()) match {
          case Some(b) => NLeaf(k, b)
          case None() => t
        }
      case NLeaf(k2, v2) =>
        if (k == k2) {
          f(Some(v2)) match {
            case Some(b) => NLeaf(k, b)
            case None() => NEmpty[B]()
          }
        } else {
          f(None[B]()) match {
            case Some(b) => split(k, b, k2, v2, pre, s)
            case None() => t
          }
        }
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
        })
        val c2 = modifiedAt(child(n, i), k, f, childPre(pre, i, s), s - 4L)
        val n2 = withChild(n, i, c2)
        ghostExpr({
          lemmaValidWithChild(n, pre, s, i, c2)
          lemmaChildShaped(n, pre, s, i)
          lemmaGetRest(n, pre, s, k, 0L)
          lemmaToListRest(n)
          lemmaToListRest(n2)
          f(getValueByKey(toList(child(n, i)), k)) match {
            case Some(b) => lemmaUpdRest(n, c2, pre, s, k, b, 0L)
            case None() => lemmaRemRest(n, c2, pre, s, k, 0L)
          }
        })
        if (c2.isEmpty && isEmptyNode(n2)) {
          ghostExpr(lemmaEmptyNode(n2))
          NEmpty[B]()
        } else n2
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t)) &&
    toList(res) == modifiedList(toList(t), k, f))

  // ----------- Operations at the root -----------------------------------------

  @ghost
  def validRoot[B](t: NTrie[B]): Boolean = valid(t, 0L, 60L)

  def get[B](t: NTrie[B], k: Long): Option[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    getAt(t, k, 0L, 60L)
  }.ensuring(res => isStrictlySorted(toList(t)) && res == getValueByKey(toList(t), k))

  def updated[B](t: NTrie[B], k: Long, v: B): NTrie[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    updatedAt(t, k, v, 0L, 60L)
  }.ensuring(res => validRoot(res) && isStrictlySorted(toList(t)) &&
    toList(res) == insertStrictlySorted(toList(t), k, v))

  def removed[B](t: NTrie[B], k: Long): NTrie[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    removedAt(t, k, 0L, 60L)
  }.ensuring(res => validRoot(res) && isStrictlySorted(toList(t)) &&
    toList(res) == removeStrictlySorted(toList(t), k))

  def modified[B](t: NTrie[B], k: Long, f: Option[B] => Option[B]): NTrie[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    modifiedAt(t, k, f, 0L, 60L)
  }.ensuring(res => validRoot(res) && isStrictlySorted(toList(t)) && toList(res) == modifiedList(toList(t), k, f))

  @ghost
  def lemmaSorted[B](t: NTrie[B]): Unit = {
    require(validRoot(t))
    lemmaRoot(0L)
    lemmaShape(t, 0L, 60L)
  }.ensuring(_ => isStrictlySorted(toList(t)))
}
