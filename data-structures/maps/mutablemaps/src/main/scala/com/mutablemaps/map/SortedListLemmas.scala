package com.mutablemaps.map

import stainless.annotation._
import stainless.collection._
import TupleListOps._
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

/** Facts about strictly sorted association lists split at a key, as the lists of the two halves of a trie are. */
object SortedListLemmas {

  @ghost
  def lemmaConcatLast[B](l1: List[(Long, B)], l2: List[(Long, B)]): Unit = {
    require(l2.nonEmpty)
    decreases(l1)
    l1 match {
      case Cons(_, t) => lemmaConcatLast(t, l2)
      case Nil() => ()
    }
  }.ensuring(_ => (l1 ++ l2).nonEmpty && (l1 ++ l2).last == l2.last)

  @ghost
  def lemmaConcatHead[B](l1: List[(Long, B)], l2: List[(Long, B)]): Unit = {
    require(l1.nonEmpty)
  }.ensuring(_ => (l1 ++ l2).nonEmpty && (l1 ++ l2).head == l1.head)

  /** The tail of a sorted list is sorted and starts above its head, and keeps its last element. */
  @ghost
  def lemmaSortedTail[B](l: List[(Long, B)]): Unit = {
    require(l.nonEmpty && isStrictlySorted(l))
  }.ensuring(_ => isStrictlySorted(l.tail) && (l.tail.isEmpty || (l.head._1 < l.tail.head._1 && l.tail.last == l.last)))

  /** The last key of a sorted list is its greatest. */
  @ghost
  def lemmaLastAboveHead[B](l: List[(Long, B)]): Unit = {
    require(l.nonEmpty && isStrictlySorted(l))
    decreases(l)
    l match {
      case Cons(_, Nil()) => ()
      case Cons(_, t) =>
        lemmaSortedTail(l)
        lemmaLastAboveHead(t)
    }
  }.ensuring(_ => l.head._1 <= l.last._1)

  @ghost
  def lemmaConcatSorted[B](l1: List[(Long, B)], l2: List[(Long, B)]): Unit = {
    require(isStrictlySorted(l1) && isStrictlySorted(l2))
    require(l1.isEmpty || l2.isEmpty || l1.last._1 < l2.head._1)
    decreases(l1)
    l1 match {
      case Cons(h, Nil()) => ()
      case Cons(h, t) =>
        lemmaSortedTail(l1)
        lemmaConcatSorted(t, l2)
        lemmaConcatHead(t, l2)
      case Nil() => ()
    }
  }.ensuring(_ => isStrictlySorted(l1 ++ l2))

  /** A key below the first key of a sorted list. */
  @ghost
  def lemmaBelow[B](l: List[(Long, B)], k: Long, v: B): Unit = {
    require(isStrictlySorted(l) && (l.isEmpty || k < l.head._1))
    decreases(l)
    l match {
      case Cons(h, t) =>
        lemmaSortedTail(l)
        lemmaBelow(t, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => getValueByKey(l, k) == None[B]() && removeStrictlySorted(l, k) == l &&
    insertStrictlySorted(l, k, v) == Cons((k, v), l))

  /** A key above the last key of a sorted list. */
  @ghost
  def lemmaAbove[B](l: List[(Long, B)], k: Long, v: B): Unit = {
    require(isStrictlySorted(l) && (l.isEmpty || l.last._1 < k))
    decreases(l)
    l match {
      case Cons(h, t) =>
        lemmaSortedTail(l)
        lemmaLastAboveHead(l)
        lemmaAbove(t, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => getValueByKey(l, k) == None[B]() && removeStrictlySorted(l, k) == l &&
    insertStrictlySorted(l, k, v) == l ++ Cons((k, v), Nil[(Long, B)]()))

  /** A key below the second list only concerns the first. */
  @ghost
  def lemmaLo[B](l1: List[(Long, B)], l2: List[(Long, B)], k: Long, v: B): Unit = {
    require(isStrictlySorted(l1) && isStrictlySorted(l2) && isStrictlySorted(l1 ++ l2))
    require(l2.nonEmpty && k < l2.head._1)
    decreases(l1)
    l1 match {
      case Cons(h, t) =>
        lemmaSortedTail(l1)
        lemmaSortedTail(l1 ++ l2)
        lemmaLo(t, l2, k, v)
      case Nil() => lemmaBelow(l2, k, v)
    }
  }.ensuring(_ =>
    getValueByKey(l1 ++ l2, k) == getValueByKey(l1, k) &&
    removeStrictlySorted(l1 ++ l2, k) == removeStrictlySorted(l1, k) ++ l2 &&
    insertStrictlySorted(l1 ++ l2, k, v) == insertStrictlySorted(l1, k, v) ++ l2)

  /** A key above the first list only concerns the second. */
  @ghost
  def lemmaHi[B](l1: List[(Long, B)], l2: List[(Long, B)], k: Long, v: B): Unit = {
    require(isStrictlySorted(l1) && isStrictlySorted(l2) && isStrictlySorted(l1 ++ l2))
    require(l1.nonEmpty && l1.last._1 < k)
    decreases(l1)
    l1 match {
      case Cons(h, Nil()) => ()
      case Cons(h, t) =>
        lemmaSortedTail(l1)
        lemmaSortedTail(l1 ++ l2)
        lemmaLastAboveHead(l1)
        lemmaHi(t, l2, k, v)
    }
  }.ensuring(_ =>
    getValueByKey(l1 ++ l2, k) == getValueByKey(l2, k) &&
    removeStrictlySorted(l1 ++ l2, k) == l1 ++ removeStrictlySorted(l2, k) &&
    insertStrictlySorted(l1 ++ l2, k, v) == l1 ++ insertStrictlySorted(l2, k, v))

  /** As lemmaLo, for lookups and removals. */
  @ghost
  def lemmaLoGR[B](l1: List[(Long, B)], l2: List[(Long, B)], k: Long): Unit = {
    require(isStrictlySorted(l1) && isStrictlySorted(l2) && isStrictlySorted(l1 ++ l2))
    require(l2.nonEmpty && k < l2.head._1)
    decreases(l1)
    l1 match {
      case Cons(h, t) =>
        lemmaSortedTail(l1)
        lemmaSortedTail(l1 ++ l2)
        lemmaLoGR(t, l2, k)
      case Nil() => lemmaBelow(l2, k, l2.head._2)
    }
  }.ensuring(_ =>
    getValueByKey(l1 ++ l2, k) == getValueByKey(l1, k) &&
    removeStrictlySorted(l1 ++ l2, k) == removeStrictlySorted(l1, k) ++ l2)

  /** As lemmaHi, for lookups and removals. */
  @ghost
  def lemmaHiGR[B](l1: List[(Long, B)], l2: List[(Long, B)], k: Long): Unit = {
    require(isStrictlySorted(l1) && isStrictlySorted(l2) && isStrictlySorted(l1 ++ l2))
    require(l1.nonEmpty && l1.last._1 < k)
    decreases(l1)
    l1 match {
      case Cons(h, Nil()) => ()
      case Cons(h, t) =>
        lemmaSortedTail(l1)
        lemmaSortedTail(l1 ++ l2)
        lemmaLastAboveHead(l1)
        lemmaHiGR(t, l2, k)
    }
  }.ensuring(_ =>
    getValueByKey(l1 ++ l2, k) == getValueByKey(l2, k) &&
    removeStrictlySorted(l1 ++ l2, k) == l1 ++ removeStrictlySorted(l2, k))
}
