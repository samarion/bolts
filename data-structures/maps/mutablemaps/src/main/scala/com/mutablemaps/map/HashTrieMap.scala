package com.mutablemaps.map

import stainless.annotation._
import stainless.collection.{ListMap => ListMapStainless, ListMapLemmas => ListMapLemmasStainless, _}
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
import stainless.math.wrapping
import MutableHashMap._

/** A persistent hash map: a trie on the hashes of the keys (`NTrie`), whose leaves hold the bindings of the keys
  * that share a hash. `empty` mixes the hashes it is given (`MixedHash`), so that the trie stays shallow.
  *
  * Its specification is `map`, the `ListMap` of its bindings, as for `MutableHashMap`, whose lemmas about buckets
  * it reuses: its trie plays the role of the `LongMap` of buckets.
  */
case class HashTrieMap[K, V](root: NTrie[List[(K, V)]], hashF: Hashable[K]) {

  @ghost
  def valid: Boolean =
    NTrie.validRoot(root) && TupleListOps.isStrictlySorted(NTrie.toList(root)) &&
    NTrie.toList(root).forall((k, v) => noDuplicateKeys(v)) &&
    allKeysSameHashInMap(ListLongMap(NTrie.toList(root)), hashF)

  /** The buckets, by hash. */
  @ghost
  def lm: ListLongMap[List[(K, V)]] = {
    require(valid)
    ListLongMap(NTrie.toList(root))
  }

  @ghost
  def map: ListMap[K, V] = {
    require(valid)
    extractMap(lm.toList)
  }

  def contains(key: K): Boolean = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashTrieMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
      if (map.contains(key)) {
        lemmaInGenericMapThenInLongMap(lm, key, hashF)
      } else if (lm.contains(hash) && getPair(lm.apply(hash), key).isDefined) {
        lemmaInLongMapThenInGenericMap(lm, key, hashF)
        check(false)
      }
    })
    NTrie.get(root, hash) match {
      case Some(bucket) => getPair(bucket, key).isDefined
      case None() => false
    }
  }.ensuring(res => res == map.contains(key))

  def get(key: K): Option[V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashTrieMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
      if (map.contains(key)) {
        lemmaInGenericMapThenInLongMap(lm, key, hashF)
        lemmaGetPairGetSameValueAsMap(lm, key, getPair(lm.apply(hash), key).get._2, hashF)
      } else if (lm.contains(hash) && getPair(lm.apply(hash), key).isDefined) {
        lemmaInLongMapThenInGenericMap(lm, key, hashF)
        check(false)
      }
    })
    NTrie.get(root, hash) match {
      case Some(bucket) => getPair(bucket, key) match {
        case Some(p) => Some(p._2)
        case None() => None[V]()
      }
      case None() => None[V]()
    }
  }.ensuring(res => res == map.get(key))

  def updated(key: K, v: V): HashTrieMap[K, V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashTrieMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
    })
    val res = HashTrieMap(NTrie.modified(root, hash,
      (cur: Option[List[(K, V)]]) => Some[List[(K, V)]](HashTrieMap.bucketUpdated(cur, key, v))), hashF)
    ghostExpr({
      @ghost val current = TupleListOps.getValueByKey(NTrie.toList(root), hash)
      @ghost val contained = current match {
        case Some(bucket) => getPair(bucket, key).isDefined
        case None() => false
      }
      @ghost val newBucket = current match {
        case Some(bucket) =>
          if (contained) Cons((key, v), removePairForKey(bucket, key)) else Cons((key, v), bucket)
        case None() => Cons((key, v), Nil[(K, V)]())
      }
      current match {
        case Some(bucket) => HashTrieMap.lemmaRemoveKey(bucket, key)
        case None() => ()
      }
      check(HashTrieMap.bucketUpdated(current, key, v) == newBucket)
      check(NTrie.toList(res.root) == TupleListOps.insertStrictlySorted(NTrie.toList(root), hash, newBucket))
      @ghost val oldMap = map
      @ghost val oldLm = lm
      check(contained == contains(key))
      HashTrieMap.lemmaGetContains(oldLm, hash)
      if (oldLm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(oldLm.toList, hash, oldLm.apply(hash))
        ListSpecs.forallContained(oldLm.toList, (k, v) => noDuplicateKeys(v), (hash, oldLm.apply(hash)))
        lemmaInLongMapAllKeySameHashThenForTuple(oldLm.toList, hash, oldLm.apply(hash), hashF)
      }
      if (contained) {
        val currentBucket = oldLm.apply(hash)
        lemmaRemovePairForKeyPreservesHash(currentBucket, key, hash, hashF)
        lemmaRemovePairForKeyPreservesNoDuplicateKeys(currentBucket, key)
        check(noDuplicateKeys(newBucket))
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToUpdateAnExistingKeyUpdateThisKeyInGenMap(oldLm, hash, newBucket, key, v, hashF)
        check(res.lm == oldLm + (hash, newBucket))
        check(res.map.eq(oldMap + (key, v)))
      } else {
        check(noDuplicateKeys(newBucket))
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToUpdateANewKeyUpdateThisKeyInGenMap(oldLm, hash, newBucket, key, v, hashF)
        check(res.lm == oldLm + (hash, newBucket))
        check(res.map.eq(oldMap + (key, v)))
      }
    })
    res
  }.ensuring(res => res.valid && res.map.eq(map + (key, v)))

  def removed(key: K): HashTrieMap[K, V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashTrieMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
    })
    // A bucket left empty is removed from the trie
    val res = HashTrieMap(NTrie.modified(root, hash,
      (cur: Option[List[(K, V)]]) => HashTrieMap.bucketRemoved(cur, key)), hashF)
    ghostExpr({
      @ghost val current = TupleListOps.getValueByKey(NTrie.toList(root), hash)
      @ghost val contained = current match {
        case Some(bucket) => getPair(bucket, key).isDefined
        case None() => false
      }
      check(contained == contains(key))
      if (!contained) {
        current match {
          case Some(bucket) =>
            HashTrieMap.lemmaRemoveKey(bucket, key)
            check(HashTrieMap.bucketRemoved(current, key) == Some(bucket))
            HashTrieMap.lemmaInsertSame(NTrie.toList(root), hash, bucket)
          case None() =>
            if (TupleListOps.containsKey(NTrie.toList(root), hash))
              TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(NTrie.toList(root), hash)
            TupleListOps.lemmaRemoveStrictlySortedNotPresentPreserves(NTrie.toList(root), hash)
        }
        check(NTrie.toList(res.root) == NTrie.toList(root))
        lemmaRemoveNotContainedDoesNotChange(lm, key, hashF)
      } else {
        @ghost val currentBucket = current.get
        @ghost val newBucket = removePairForKey(currentBucket, key)
        HashTrieMap.lemmaRemoveKey(currentBucket, key)
        check(HashTrieMap.bucketRemoved(current, key) == (newBucket match {
          case Nil() => None[List[(K, V)]]()
          case _ => Some(newBucket)
        }))
        @ghost val oldMap = map
        @ghost val oldLm = lm
        HashTrieMap.lemmaGetContains(oldLm, hash)
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(oldLm.toList, hash, oldLm.apply(hash))
        ListSpecs.forallContained(oldLm.toList, (k, v) => noDuplicateKeys(v), (hash, oldLm.apply(hash)))
        lemmaInLongMapAllKeySameHashThenForTuple(oldLm.toList, hash, currentBucket, hashF)
        lemmaRemovePairForKeyPreservesNoDuplicateKeys(currentBucket, key)
        lemmaRemovePairForKeyPreservesHash(currentBucket, key, hash, hashF)
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToRemoveAKeyRemoveThisKeyInGenMap(oldLm, hash, newBucket, key, hashF)
        if (newBucket.isEmpty) {
          HashTrieMap.lemmaEmptyBucketIsRemoval(oldLm.toList, hash)
          ListLongMapLemmas.removeValidProp(oldLm, (k, v) => allKeysSameHash(v, k, hashF), hash)
          check(res.lm == oldLm - hash)
          check(res.map == extractMap((oldLm + (hash, newBucket)).toList))
        } else {
          check(res.lm == oldLm + (hash, newBucket))
        }
        check(res.map.eq(oldMap - key))
      }
    })
    res
  }.ensuring(res => res.valid && res.map.eq(map - key))

  /** The bindings, in the order of `map`. */
  def toList: List[(K, V)] = {
    require(valid)
    ghostExpr(HashTrieMap.lemmaExtractMapFlat(NTrie.toList(root), hashF))
    HashTrieMap.bindingsAt(root, Nil[(K, V)]())
  }.ensuring(res => res == map.toList)

  /** The number of bindings, in time linear in it. */
  def size: BigInt = {
    require(valid)
    ghostExpr({
      HashTrieMap.lemmaExtractMapFlat(NTrie.toList(root), hashF)
      HashTrieMap.lemmaFlatSize(NTrie.toList(root), Nil[(K, V)]())
    })
    HashTrieMap.sizeAt(root)
  }.ensuring(res => res == map.toList.size)
}

/** A hash whose bits are spread by a bijection, the finalizer of MurmurHash3: keys of different hashes keep
  * different mixed hashes, and nearby hashes get unrelated ones. Only performance depends on it: the map is
  * correct for any hash.
  */
case class MixedHash[K](underlying: Hashable[K]) extends Hashable[K] {
  @pure
  def hash(k: K): Long = MixedHash.mix(underlying.hash(k))
}

object MixedHash {
  def mix(h: Long): Long = {
    val a = h ^ (h >>> 33)
    val b = wrapping(a * 0xff51afd7ed558ccdL)
    val c = b ^ (b >>> 33)
    val d = wrapping(c * 0xc4ceb9fe1a85ec53L)
    d ^ (d >>> 33)
  }
}

object HashTrieMap {

  // ----------- Iteration -------------------------------------------------------

  /** The bindings of a bucket in reverse order, before `acc`: the order in which `extractMap` adds them. */
  def revApp[K, V](b: List[(K, V)], acc: List[(K, V)]): List[(K, V)] = {
    decreases(b)
    b match {
      case Cons(p, t) => revApp(t, Cons(p, acc))
      case Nil() => acc
    }
  }

  /** The bindings of buckets, in the order of `extractMap`, before `acc`. */
  @ghost
  def flat[K, V](l: List[(Long, List[(K, V)])], acc: List[(K, V)]): List[(K, V)] = {
    decreases(l)
    l match {
      case Cons((_, b), tl) => revApp(b, flat(tl, acc))
      case Nil() => acc
    }
  }

  @ghost
  def lemmaFlatConcat[K, V](l1: List[(Long, List[(K, V)])], l2: List[(Long, List[(K, V)])], acc: List[(K, V)]): Unit = {
    decreases(l1)
    l1 match {
      case Cons(_, t) => lemmaFlatConcat(t, l2, acc)
      case Nil() => ()
    }
  }.ensuring(_ => flat(l1 ++ l2, acc) == flat(l1, flat(l2, acc)))

  /** The bindings of the buckets of `t`, before `acc`. */
  def bindingsAt[K, V](t: NTrie[List[(K, V)]], acc: List[(K, V)]): List[(K, V)] = {
    t match {
      case NEmpty() => acc
      case NLeaf(_, b) => revApp(b, acc)
      case n: NNode[List[(K, V)]] =>
      val r15 = bindingsAt(n.c15, acc)
      val r14 = bindingsAt(n.c14, r15)
      val r13 = bindingsAt(n.c13, r14)
      val r12 = bindingsAt(n.c12, r13)
      val r11 = bindingsAt(n.c11, r12)
      val r10 = bindingsAt(n.c10, r11)
      val r9 = bindingsAt(n.c9, r10)
      val r8 = bindingsAt(n.c8, r9)
      val r7 = bindingsAt(n.c7, r8)
      val r6 = bindingsAt(n.c6, r7)
      val r5 = bindingsAt(n.c5, r6)
      val r4 = bindingsAt(n.c4, r5)
      val r3 = bindingsAt(n.c3, r4)
      val r2 = bindingsAt(n.c2, r3)
      val r1 = bindingsAt(n.c1, r2)
      val r0 = bindingsAt(n.c0, r1)
      ghostExpr({
        lemmaFlatConcat(NTrie.toList(n.c0), NTrie.toList(n.c1) ++ (NTrie.toList(n.c2) ++ (NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c1), NTrie.toList(n.c2) ++ (NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c2), NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c3), NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c4), NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c5), NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c6), NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c7), NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c8), NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c9), NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c10), NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))), acc)
        lemmaFlatConcat(NTrie.toList(n.c11), NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))), acc)
        lemmaFlatConcat(NTrie.toList(n.c12), NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))), acc)
        lemmaFlatConcat(NTrie.toList(n.c13), NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)), acc)
        lemmaFlatConcat(NTrie.toList(n.c14), NTrie.toList(n.c15), acc)
      })
      r0
    }
  }.ensuring(res => res == flat(NTrie.toList(t), acc))

  @ghost
  def bucketsSize[K, V](l: List[(Long, List[(K, V)])]): BigInt = {
    decreases(l)
    l match {
      case Cons((_, b), tl) => b.size + bucketsSize(tl)
      case Nil() => BigInt(0)
    }
  }

  @ghost
  def lemmaBucketsSizeConcat[K, V](l1: List[(Long, List[(K, V)])], l2: List[(Long, List[(K, V)])]): Unit = {
    decreases(l1)
    l1 match {
      case Cons(_, t) => lemmaBucketsSizeConcat(t, l2)
      case Nil() => ()
    }
  }.ensuring(_ => bucketsSize(l1 ++ l2) == bucketsSize(l1) + bucketsSize(l2))

  /** The number of bindings in the buckets of `t`. */
  def sizeAt[K, V](t: NTrie[List[(K, V)]]): BigInt = {
    t match {
      case NEmpty() => BigInt(0)
      case NLeaf(_, b) => b.size
      case n: NNode[List[(K, V)]] =>
      val s15 = sizeAt(n.c15)
      val s14 = sizeAt(n.c14) + s15
      val s13 = sizeAt(n.c13) + s14
      val s12 = sizeAt(n.c12) + s13
      val s11 = sizeAt(n.c11) + s12
      val s10 = sizeAt(n.c10) + s11
      val s9 = sizeAt(n.c9) + s10
      val s8 = sizeAt(n.c8) + s9
      val s7 = sizeAt(n.c7) + s8
      val s6 = sizeAt(n.c6) + s7
      val s5 = sizeAt(n.c5) + s6
      val s4 = sizeAt(n.c4) + s5
      val s3 = sizeAt(n.c3) + s4
      val s2 = sizeAt(n.c2) + s3
      val s1 = sizeAt(n.c1) + s2
      val s0 = sizeAt(n.c0) + s1
      ghostExpr({
        lemmaBucketsSizeConcat(NTrie.toList(n.c0), NTrie.toList(n.c1) ++ (NTrie.toList(n.c2) ++ (NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c1), NTrie.toList(n.c2) ++ (NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c2), NTrie.toList(n.c3) ++ (NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c3), NTrie.toList(n.c4) ++ (NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c4), NTrie.toList(n.c5) ++ (NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c5), NTrie.toList(n.c6) ++ (NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c6), NTrie.toList(n.c7) ++ (NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c7), NTrie.toList(n.c8) ++ (NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c8), NTrie.toList(n.c9) ++ (NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c9), NTrie.toList(n.c10) ++ (NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c10), NTrie.toList(n.c11) ++ (NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c11), NTrie.toList(n.c12) ++ (NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c12), NTrie.toList(n.c13) ++ (NTrie.toList(n.c14) ++ (NTrie.toList(n.c15))))
        lemmaBucketsSizeConcat(NTrie.toList(n.c13), NTrie.toList(n.c14) ++ (NTrie.toList(n.c15)))
        lemmaBucketsSizeConcat(NTrie.toList(n.c14), NTrie.toList(n.c15))
      })
      s0
    }
  }.ensuring(res => res == bucketsSize(NTrie.toList(t)))

  @ghost
  def lemmaRevAppSize[K, V](b: List[(K, V)], acc: List[(K, V)]): Unit = {
    decreases(b)
    b match {
      case Cons(p, t) => lemmaRevAppSize(t, Cons(p, acc))
      case Nil() => ()
    }
  }.ensuring(_ => revApp(b, acc).size == b.size + acc.size)

  @ghost
  def lemmaFlatSize[K, V](l: List[(Long, List[(K, V)])], acc: List[(K, V)]): Unit = {
    decreases(l)
    l match {
      case Cons((_, b), tl) =>
        lemmaFlatSize(tl, acc)
        lemmaRevAppSize(b, flat(tl, acc))
      case Nil() => ()
    }
  }.ensuring(_ => flat(l, acc).size == bucketsSize(l) + acc.size)

  /** Whether no key of `b` is in `acc`. */
  @ghost
  def noneIn[K, V](b: List[(K, V)], acc: ListMap[K, V]): Boolean = {
    decreases(b)
    b match {
      case Cons(p, t) => !acc.contains(p._1) && noneIn(t, acc)
      case Nil() => true
    }
  }

  /** Adding the bindings of a bucket whose keys are new prepends them, in reverse. */
  @ghost
  def lemmaAddBucket[K, V](b: List[(K, V)], acc: ListMap[K, V]): Unit = {
    require(noDuplicateKeys(b) && noneIn(b, acc))
    decreases(b)
    b match {
      case Cons((k, v), t) =>
        check(!acc.contains(k) && noneIn(t, acc) && !MutableHashMap.containsKey(t, k) && noDuplicateKeys(t))
        check((acc + (k, v)).toList == Cons((k, v), acc.toList))
        lemmaAddStillNotContains(t, acc, k, v)
        lemmaAddBucket(t, acc + (k, v))
      case Nil() => ()
    }
  }.ensuring(_ => addToMapMapFromBucket(b, acc).toList == revApp(b, acc.toList))

  @ghost
  def lemmaAddStillNotContains[K, V](t: List[(K, V)], acc: ListMap[K, V], k: K, v: V): Unit = {
    require(noneIn(t, acc) && !MutableHashMap.containsKey(t, k))
    decreases(t)
    t match {
      case Cons(p, tl) =>
        check(p._1 != k && !acc.contains(p._1))
        ListMapLemmas.addStillNotContains(acc, k, v, p._1)
        lemmaAddStillNotContains(tl, acc, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => noneIn(t, acc + (k, v)))

  /** The keys of a bucket of hash `h` are not in the map of buckets of other hashes. */
  @ghost
  def lemmaBucketNotInTail[K, V](b: List[(K, V)], h: Long, tl: List[(Long, List[(K, V)])], hashF: Hashable[K]): Unit = {
    require(TupleListOps.isStrictlySorted(tl) && tl.forall((k, v) => noDuplicateKeys(v)))
    require(allKeysSameHashInMap(ListLongMap(tl), hashF) && allKeysSameHash(b, h, hashF))
    require(!TupleListOps.containsKey(tl, h))
    decreases(b)
    b match {
      case Cons(p, t) =>
        check(hashF.hash(p._1) == h && allKeysSameHash(t, h, hashF))
        if (extractMap(tl).contains(p._1)) {
          lemmaInGenMapThenLongMapContainsHash(ListLongMap(tl), p._1, hashF)
          check(TupleListOps.containsKey(tl, hashF.hash(p._1)))
          check(false)
        }
        lemmaBucketNotInTail(t, h, tl, hashF)
      case Nil() => ()
    }
  }.ensuring(_ => noneIn(b, extractMap(tl)))

  /** `extractMap` lists the bindings of the buckets, each in reverse. */
  @ghost
  def lemmaExtractMapFlat[K, V](l: List[(Long, List[(K, V)])], hashF: Hashable[K]): Unit = {
    require(TupleListOps.isStrictlySorted(l) && l.forall((k, v) => noDuplicateKeys(v)))
    require(allKeysSameHashInMap(ListLongMap(l), hashF))
    decreases(l)
    l match {
      case Cons((h, b), tl) =>
        SortedListLemmas.lemmaSortedTail(l)
        if (tl.nonEmpty) SortedListLemmas.lemmaBelow(tl, h, b)
        if (TupleListOps.containsKey(tl, h)) TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(tl, h)
        lemmaExtractMapFlat(tl, hashF)
        lemmaBucketNotInTail(b, h, tl, hashF)
        lemmaAddBucket(b, extractMap(tl))
      case Nil() => ()
    }
  }.ensuring(_ => extractMap(l).toList == flat(l, Nil[(K, V)]()))

  /** `removePairForKey`, without its precondition, so that the trie can apply it to any bucket. */
  def removeKey[K, V](l: List[(K, V)], key: K): List[(K, V)] = {
    decreases(l)
    l match {
      case Cons(hd, tl) if hd._1 == key => tl
      case Cons(hd, tl) => Cons(hd, removeKey(tl, key))
      case Nil() => l
    }
  }

  @ghost
  def lemmaRemoveKey[K, V](l: List[(K, V)], key: K): Unit = {
    require(noDuplicateKeys(l))
    decreases(l)
    l match {
      case Cons(hd, tl) => lemmaRemoveKey(tl, key)
      case Nil() => ()
    }
  }.ensuring(_ => removeKey(l, key) == removePairForKey(l, key) && (getPair(l, key).isDefined || removeKey(l, key) == l))

  /** The bucket of a key's hash once the key is bound to `v`. */
  def bucketUpdated[K, V](cur: Option[List[(K, V)]], key: K, v: V): List[(K, V)] = cur match {
    case Some(bucket) => Cons((key, v), removeKey(bucket, key))
    case None() => Cons((key, v), Nil[(K, V)]())
  }

  /** The bucket of a key's hash once the key is removed, or `None` if the key emptied it. */
  def bucketRemoved[K, V](cur: Option[List[(K, V)]], key: K): Option[List[(K, V)]] = cur match {
    case Some(bucket) =>
      val nb = removeKey(bucket, key)
      nb match {
        case Nil() if bucket.nonEmpty => None[List[(K, V)]]()
        case _ => Some(nb)
      }
    case None() => None[List[(K, V)]]()
  }

  /** Binding a key to its current value changes nothing. */
  @ghost
  def lemmaInsertSame[B](l: List[(Long, B)], k: Long, v: B): Unit = {
    require(TupleListOps.isStrictlySorted(l) && TupleListOps.getValueByKey(l, k) == Some[B](v))
    decreases(l)
    l match {
      case Cons(hd, tl) =>
        if (hd._1 < k) lemmaInsertSame(tl, k, v)
        else if (hd._1 > k) SortedListLemmas.lemmaBelow(l, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => TupleListOps.insertStrictlySorted(l, k, v) == l)

  def empty[K, V](hashF: Hashable[K]): HashTrieMap[K, V] = {
    HashTrieMap[K, V](NEmpty[List[(K, V)]](), MixedHash(hashF))
  }.ensuring(res => res.valid && res.map == ListMap.empty[K, V])

  /** An empty bucket holds no binding, as no bucket. */
  @ghost
  def lemmaEmptyBucketIsRemoval[K, V](l: List[(Long, List[(K, V)])], h: Long): Unit = {
    require(TupleListOps.isStrictlySorted(l) && l.forall((k, v) => noDuplicateKeys(v)))
    decreases(l)
    TupleListOps.lemmaInsertStrictlySortedPreservesForall(l, h, Nil[(K, V)](), (k, v) => noDuplicateKeys(v))
    l match {
      case Cons(hd, tl) =>
        if (hd._1 < h) lemmaEmptyBucketIsRemoval(tl, h)
        else if (hd._1 > h) SortedListLemmas.lemmaBelow(l, h, Nil[(K, V)]())
      case Nil() => ()
    }
  }.ensuring(_ => {
    val ins = TupleListOps.insertStrictlySorted(l, h, Nil[(K, V)]())
    val rem = TupleListOps.removeStrictlySorted(l, h)
    ins.forall((k, v) => noDuplicateKeys(v)) && rem.forall((k, v) => noDuplicateKeys(v)) &&
    extractMap(ins) == extractMap(rem)
  })

  @ghost
  def lemmaGetContains[B](lm: ListLongMap[B], h: Long): Unit = {
    if (lm.get(h).isDefined) TupleListOps.lemmaGetValueByKeyIsDefinedImpliesContainsKey(lm.toList, h)
    if (lm.contains(h)) TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(lm.toList, h)
  }.ensuring(_ => lm.contains(h) == lm.get(h).isDefined)
}
