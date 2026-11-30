package com.mutablemaps.map

import stainless.annotation._
import stainless.math.wrapping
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

object LongTrieBits {
  /** Whether bit `m` of `k` is zero. */
  @inline def zero(k: Long, m: Long): Boolean = (k & m) == 0L

  /** The bits of `k` strictly above the bit `m`. */
  @inline def maskAbove(k: Long, m: Long): Long = k & ~(m | wrapping(m - 1L))

  /** Whether `k` agrees with `p` on the bits strictly above `m`. */
  @inline def matchPrefix(k: Long, p: Long, m: Long): Boolean = maskAbove(k, m) == p

  /** Whether `m` has exactly one bit set. */
  @inline def isBit(m: Long): Boolean = m != 0L && (m & wrapping(m - 1L)) == 0L

  /** Whether the bit `m` is strictly above the bit `m2`. */
  @inline def above(m: Long, m2: Long): Boolean = maskAbove(m, m2) == m

  /** The highest bit set in `x`. */
  def highestBit(x: Long): Long = {
    require(x != 0L)
    val x1 = x | (x >>> 1)
    val x2 = x1 | (x1 >>> 2)
    val x3 = x2 | (x2 >>> 4)
    val x4 = x3 | (x3 >>> 8)
    val x5 = x4 | (x4 >>> 16)
    val x6 = x5 | (x5 >>> 32)
    x6 - (x6 >>> 1)
  }.ensuring(res => isBit(res) && !zero(x, res) && maskAbove(x, res) == 0L)

  /** The bit on which `k1` and `k2` differ first, from the top. */
  def branchingBit(k1: Long, k2: Long): Long = {
    require(k1 != k2)
    highestBit(k1 ^ k2)
  }.ensuring(res => isBit(res) && zero(k1, res) != zero(k2, res) && maskAbove(k1, res) == maskAbove(k2, res))

  /** The keys of the half with bit `m` zero come first in signed order, except for the sign bit. */
  @inline def firstHalf(k: Long, m: Long): Boolean = zero(k, m) != (m == Long.MinValue)

  @ghost
  def lemmaHalvesOrdered(a: Long, b: Long, p: Long, m: Long): Unit = {
    require(isBit(m) && matchPrefix(a, p, m) && matchPrefix(b, p, m) && firstHalf(a, m) && !firstHalf(b, m))
  }.ensuring(_ => a < b)

  /** A key in the block (p2, m2), with `k` outside it, falls on the side of the block's prefix at the bit where
    * `k` and the prefix differ.
    */
  @ghost
  def lemmaJoin(a: Long, p2: Long, m2: Long, k: Long): Unit = {
    require(isBit(m2) && maskAbove(p2, m2) == p2 && matchPrefix(a, p2, m2) && !matchPrefix(k, p2, m2))
    val m = branchingBit(k, p2)
    assert(above(m, m2))
  }.ensuring(_ => {
    val m = branchingBit(k, p2)
    above(m, m2) && matchPrefix(a, maskAbove(k, m), m) && zero(a, m) == zero(p2, m)
  })

  /** A key of a child block lies in its parent's half. */
  @ghost
  def lemmaNested(a: Long, p: Long, m: Long, p2: Long, m2: Long): Unit = {
    require(isBit(m) && isBit(m2) && above(m, m2) && matchPrefix(a, p2, m2) && maskAbove(p2, m2) == p2 && matchPrefix(p2, p, m))
  }.ensuring(_ => matchPrefix(a, p, m) && zero(a, m) == zero(p2, m))

  /** Two keys in the same half of the block (p, m) first differ below `m`. */
  @ghost
  def lemmaJoinInside(k: Long, k2: Long, p: Long, m: Long): Unit = {
    require(isBit(m) && k != k2 && matchPrefix(k, p, m) && matchPrefix(k2, p, m) && zero(k, m) == zero(k2, m))
  }.ensuring(_ => {
    val m2 = branchingBit(k, k2)
    above(m, m2) && matchPrefix(maskAbove(k, m2), p, m) && zero(maskAbove(k, m2), m) == zero(k, m)
  })

  @ghost
  def lemmaAboveTrans(m1: Long, m2: Long, m3: Long): Unit = {
    require(isBit(m1) && isBit(m2) && isBit(m3) && above(m1, m2) && above(m2, m3))
  }.ensuring(_ => above(m1, m3))

  /** A key matches its own prefix, and a prefix is its own prefix. */
  @ghost
  def lemmaOwnPrefix(k: Long, m: Long): Unit = {
    require(isBit(m))
  }.ensuring(_ => matchPrefix(k, maskAbove(k, m), m) && maskAbove(maskAbove(k, m), m) == maskAbove(k, m))
}
