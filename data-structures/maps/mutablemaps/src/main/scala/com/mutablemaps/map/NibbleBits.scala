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
import stainless.math.wrapping

/** The positions of a trie that reads the keys 4 bits at a time, from the top. Keys are compared in signed order,
  * which is the unsigned order of the keys with their sign bit flipped (`flip`): the trie reads the bits of
  * `flip(k)`.
  *
  * A position (pre, s) holds the keys `k` whose `flip(k)` agrees with `pre` on the bits above `s + 3`. A node there
  * splits them on their bits `s` to `s + 3` (`idx`), its child `i` being at position (`childPre(pre, i, s)`,
  * `s - 4`). The root is at (0, 60), and a position with `s = -4` holds a single key.
  */
object NibbleBits {
  @inline def flip(k: Long): Long = k ^ Long.MinValue

  /** The bits of a position's prefix, the bits above `s + 3`. */
  def blockMask(s: Long): Long = {
    require(0L <= s && s <= 60L)
    ~wrapping((16L << s) - 1L)
  }

  @inline def validShift(s: Long): Boolean = 0L <= s && s <= 60L && (s & 3L) == 0L

  /** Whether the shift of a position is valid: that of a node, or -4. */
  @inline def validPos(s: Long): Boolean = validShift(s) || s == -4L

  def inPos(k: Long, pre: Long, s: Long): Boolean = {
    require(validPos(s))
    if (s < 0L) flip(k) == pre else (flip(k) & blockMask(s)) == pre
  }

  def aligned(pre: Long, s: Long): Boolean = {
    require(validPos(s))
    if (s < 0L) true else (pre & blockMask(s)) == pre
  }

  def idx(k: Long, s: Long): Long = {
    require(validShift(s))
    (flip(k) >>> s) & 15L
  }.ensuring(res => 0L <= res && res < 16L)

  def childPre(pre: Long, i: Long, s: Long): Long = {
    require(validShift(s) && 0L <= i && i < 16L)
    pre | (i << s)
  }

  /** A key of a position is in the position of its child. */
  @ghost
  def lemmaToChild(k: Long, pre: Long, s: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && inPos(k, pre, s))
  }.ensuring(_ => aligned(childPre(pre, idx(k, s), s), s - 4L) && inPos(k, childPre(pre, idx(k, s), s), s - 4L))

  /** A key of the position of a child is in the position of its parent, with the child's index. */
  @ghost
  def lemmaFromChild(k: Long, pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && 0L <= i && i < 16L && inPos(k, childPre(pre, i, s), s - 4L))
  }.ensuring(_ => inPos(k, pre, s) && idx(k, s) == i)

  @ghost
  def lemmaChildAligned(pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && 0L <= i && i < 16L)
  }.ensuring(_ => aligned(childPre(pre, i, s), s - 4L))

  /** The keys of a position are ordered as their indices. */
  @ghost
  def lemmaOrdered(a: Long, b: Long, pre: Long, s: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && inPos(a, pre, s) && inPos(b, pre, s) && idx(a, s) < idx(b, s))
  }.ensuring(_ => a < b)

  /** Two different keys of a position at the last level differ in their index. */
  @ghost
  def lemmaLastLevel(a: Long, b: Long, pre: Long): Unit = {
    require(aligned(pre, 0L) && inPos(a, pre, 0L) && inPos(b, pre, 0L) && a != b)
  }.ensuring(_ => idx(a, 0L) != idx(b, 0L))

  @ghost
  def lemmaRoot(k: Long): Unit = {
  }.ensuring(_ => aligned(0L, 60L) && inPos(k, 0L, 60L))
}
