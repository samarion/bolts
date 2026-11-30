package com.mutablemaps.map

import stainless.annotation._
import stainless.collection.{ListMap => ListMapStainless, ListMapLemmas => ListMapLemmasStainless, _}
import stainless.lang.{ghost => ghostExpr, _}
import stainless.lang.StaticChecks._
import stainless.proof.check
import MutableHashMap._

/** A persistent hash map: a Patricia trie on the hashes of the keys, whose leaves hold the bindings of the keys
  * that share a hash. Its specification is `map`, the `ListMap` of its bindings, as for `MutableHashMap`, whose
  * lemmas about buckets it reuses: its trie plays the role of the `LongMap` of buckets.
  */
case class HashTrieMap[K, V](root: LongTrie[List[(K, V)]], hashF: Hashable[K]) {

  @ghost
  def valid: Boolean =
    LongTrie.valid(root) && TupleListOps.isStrictlySorted(LongTrie.toList(root)) &&
    LongTrie.toList(root).forall((k, v) => noDuplicateKeys(v)) &&
    allKeysSameHashInMap(ListLongMap(LongTrie.toList(root)), hashF)

  /** The buckets, by hash. */
  @ghost
  def lm: ListLongMap[List[(K, V)]] = {
    require(valid)
    ListLongMap(LongTrie.toList(root))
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
    LongTrie.get(root, hash) match {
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
    LongTrie.get(root, hash) match {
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
    val current = LongTrie.get(root, hash)
    val contained = current match {
      case Some(bucket) => getPair(bucket, key).isDefined
      case None() => false
    }
    val newBucket = current match {
      case Some(bucket) =>
        if (contained) Cons((key, v), removePairForKey(bucket, key)) else Cons((key, v), bucket)
      case None() => Cons((key, v), Nil[(K, V)]())
    }
    val res = HashTrieMap(LongTrie.updated(root, hash, newBucket), hashF)

    ghostExpr({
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
    val current = LongTrie.get(root, hash)
    val contained = current match {
      case Some(bucket) => getPair(bucket, key).isDefined
      case None() => false
    }
    if (!contained) {
      ghostExpr({
        check(contained == contains(key))
        lemmaRemoveNotContainedDoesNotChange(lm, key, hashF)
      })
      this
    } else {
      val currentBucket = current.get
      val newBucket = removePairForKey(currentBucket, key)
      val res = HashTrieMap(LongTrie.updated(root, hash, newBucket), hashF)
      ghostExpr({
        @ghost val oldMap = map
        @ghost val oldLm = lm
        check(contained == contains(key))
        HashTrieMap.lemmaGetContains(oldLm, hash)
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(oldLm.toList, hash, oldLm.apply(hash))
        ListSpecs.forallContained(oldLm.toList, (k, v) => noDuplicateKeys(v), (hash, oldLm.apply(hash)))
        lemmaInLongMapAllKeySameHashThenForTuple(oldLm.toList, hash, currentBucket, hashF)
        lemmaRemovePairForKeyPreservesNoDuplicateKeys(currentBucket, key)
        lemmaRemovePairForKeyPreservesHash(currentBucket, key, hash, hashF)
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToRemoveAKeyRemoveThisKeyInGenMap(oldLm, hash, newBucket, key, hashF)
        check(res.lm == oldLm + (hash, newBucket))
        check(res.map.eq(oldMap - key))
      })
      res
    }
  }.ensuring(res => res.valid && res.map.eq(map - key))
}

object HashTrieMap {

  def empty[K, V](hashF: Hashable[K]): HashTrieMap[K, V] = {
    HashTrieMap[K, V](Empty[List[(K, V)]](), hashF)
  }.ensuring(res => res.valid && res.map == ListMap.empty[K, V])

  @ghost
  def lemmaGetContains[B](lm: ListLongMap[B], h: Long): Unit = {
    if (lm.get(h).isDefined) TupleListOps.lemmaGetValueByKeyIsDefinedImpliesContainsKey(lm.toList, h)
    if (lm.contains(h)) TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(lm.toList, h)
  }.ensuring(_ => lm.contains(h) == lm.get(h).isDefined)
}
