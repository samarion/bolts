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
