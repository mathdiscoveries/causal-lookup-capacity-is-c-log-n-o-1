# Causal lookup capacity is C log n + O(1) (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

In a causally masked softmax attention head, query `i` sees only the keys `1, …, i`. In a lookup it should put its softmax
weight on key `i`. With the scores `β⟨q_i,k_j⟩` that weight is

`A_i = e^{β⟨q_i,k_i⟩} / Σ_(j ≤ i) e^{β⟨q_i,k_j⟩}`,

where `β > 0` is the inverse temperature. How large can the total `A_1 + … + A_n` be when all queries `q_i` and all keys `k_i`
are unit vectors in `ℝ^d`?

Let `C = e^β / Φ`, where `Φ` is the average of `e^{β⟨x,y⟩}` over a uniform unit vector `y`. It does not depend on the unit
vector `x`. Let `S_n` be the largest total over all unit queries and unit keys, and `S_n^=` the largest total when every query
equals its key. Put `B = 1 + C (2β + d/4)`. All logarithms are natural.

## Results

Throughout this list `d ≥ 2` and `n ≥ 1` are integers and `β > 0`, unless an entry says otherwise. All 10 theorems are
proved in Lean without `sorry`, without `native_decide` and without a cited result as a hypothesis. They are the theorems
listed in `comparator.json`, in the namespace `CausalAttentionLookupCapacityLogLaw`.

1. `causal_lookup_log_law`. The main statement, for fixed `d` and `β`.
   - Without a mask, where every query sees all `n` keys, `C` is the least upper bound of the total over all `n` and all unit
     queries and keys. The largest total for `n` lookups tends to `C` as `n → ∞`.
   - With the causal mask `S_n` is attained, and some number `b`, which may depend on `d` and `β`, satisfies
     `|S_n - C log n| ≤ b` for all `n`. No unit queries and unit keys have a total above `C log n + b`, also after any
     reordering of the keys, and some unit keys with `q_i = k_i` reach at least `C log n - b`.
   - `S_n / (C log n) → 1` as `n → ∞`.
2. `sphere_mean_constant`. The average `Φ` is the same for every unit vector `x`.
3. `unmasked_capacity`. Without a mask the largest total is attained and is at most `C`, and some unit keys with `q_i = k_i`
   have a total of at least `n / (1 + (n-1)/C)`.
4. `sphere_bounds`. `S_n^=` and `S_n` are attained, and `C log(1+n/C) ≤ S_n^= ≤ S_n ≤ C log n + B`. The bound `C log n + B`
   also holds for the total of all queries with `|q_i| ≤ 1` and unit keys.
5. `sphere_asymptotics`. For fixed `d` and `β`, `S_n / log n` and `S_n^= / log n` tend to `C`, and `S_n - C log n` and
   `S_n^= - C log n` are bounded in `n`.
6. `convex_bounds`. Let `X` be a nonempty compact convex subset of `ℝ^d` with diameter `D`, for any `d`, and take the scores
   `-(β/2)|q_i-k_j|²` with queries and keys in `X`. Let `E` be the least value of `∬ e^{-(β/2)|x-y|²} dμ(x) dμ(y)` over Borel
   probability measures `μ` on `X`. It is attained and positive. The largest total `S_n(X)`, and the largest total `S_n^=(X)`
   when every query equals its key, are attained, and
   `log(1+nE)/E ≤ S_n^=(X) ≤ S_n(X) ≤ (log n + βD² + d/4)/E + 1`.
7. `convex_asymptotics`. For fixed `X` and `β` as in item 6, `S_n(X) - log(n)/E` and `S_n^=(X) - log(n)/E` are bounded in `n`.
8. `context_length_limit`. Let `0 ≤ ε < 1`. If the total for unit queries and unit keys is at least `(1-ε) n`, then
   `(1-ε) n ≤ C log n + B` and `n ≤ 2a (log(2a) - 1) + 2b`, with `a = C/(1-ε)` and `b = B/(1-ε)`.
9. `key_biases`. Take the scores `β⟨q_i,k_j⟩ + c j`, for any `d` and `n`. For every `c > 0` and all unit queries and unit keys the
   total lies between `n / (1 + e^{2β}/(e^c - 1))` and `n`. For fixed unit queries and unit keys it tends to `n` as `c → ∞`. So the law
   needs scores without such a bias.
10. `additive_term_one_fails`. For `d = 2`, `β = 20` and `n = 150`, the keys at the angles `4i/149`, `i = 0, …, 149`, with each
    query one radian ahead of its key, have a total of `57.092`, while `1 + C log n` is `56.810`, both up to an error below
    `0.001`. So `B` cannot be replaced by `1`.

## What is not shown

The factor `log n` is a statement about growth for fixed `d` and `β`, not an identity at finite `n`. The best additive term is
not determined. The theorems bound the largest total over all choices of queries and keys. They do not say that training finds
such a choice, and they do not bound the accuracy of a transformer. See `BARRIERS.md`.

## Files

- `Challenge.lean`: the definitions and the 10 statements, with placeholder proofs. `Solution.lean` imports the library, which
  proves them.
- `CausalAttentionLookupCapacityLogLaw/Defs.lean`: the same definitions for the library. `Basic.lean`: first facts about them.
- `Gauss.lean`, `SphereMoments.lean`, `SphereExp.lean`, `SphereLaw.lean`: Gaussian integrals, the moments of a random
  direction, and the function `Φ`.
- `Bump.lean`, `Potential.lean`: the Gaussian factorization of the kernel, and the two lemmas behind the upper bounds.
- `Greedy.lean`: the choice of keys for the lower bounds. `Attained.lean`: the maxima exist.
- `Sphere.lean`: the bounds for unit vectors. `Remark.lean`: a remark of the written proof on why the query is moved.
- `EnergyMin.lean`, `ConvexSet.lean`: the least energy, and `convex_bounds`.
- `Limits.lean`: elementary limits. `Bias.lean`: `key_biases`.
- `Numerics.lean`, `Example.lean`: integer bounds that the kernel evaluates, and `additive_term_one_fails`.
- `Main.lean`: the other seven compared theorems.
- `Sanity.lean`: 57 theorems, which give data that meet the hypotheses of each compared theorem that has hypotheses and, for
  every definition in `Challenge.lean`, a statement that holds and one that fails.
- `Verify.lean`: prints the axioms of all 251 public theorems of the library, `Sanity.lean` included. Only `propext`,
  `Classical.choice` and `Quot.sound` occur.
- `sources/`: the statement in words, the written proof, the search log for earlier work, and `sources/lean-proof.md`, which
  matches the written proof with the Lean proof.

## Prior Work and Antecedents

The upper bound `C` for a head without a mask is earlier work, in Section 3.1 of the first entry of this list. That section also moves the queries in the same way as the proof here. An upper bound of the order
`log n` under a causal mask follows from Theorem 5 of arXiv:2611.01472, with another constant. No theorem in this package assumes a result from any of these
works. A related Lean package by the same author, "Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys" (not published), also proves a law
`C log n + O(1)` for unit queries and keys, with other additive terms. Four modules here are adapted from it: `Gauss.lean`,
`SphereMoments.lean`, `SphereExp.lean` and `SphereLaw.lean`.

- *[Sharp Support and Memory Bounds for Weighted Softmax Attention](https://doi.org/10.5281/zenodo.25131000)*, version 1.1, Section 3.1 and Proposition 4. A head without a mask. Section 3.1 bounds the total by C for unit keys with any positive weights, and it already moves the query until its midpoint with the key is a unit vector. That bound is proved here again, for keys of equal weight, in `unmasked_capacity` and `causal_lookup_log_law`. The step that moves the query is used in the lemmas `exists_lift` and `weight_le_lift`, and through them also under a causal mask, in `sphere_bounds`. Proposition 4 gives the total on a compact convex set as the reciprocal of a least energy. No causal mask. This is version 1.1. Version 1.0 is doi:10.5281/zenodo.25112268, which the search log and fidelity.json cite. The record gives the author only as Anonymous.
- *[The Memory Cost of Reliable Multi-Query Recall](https://doi.org/10.5281/zenodo.25261502)*, Zenodo record. Bits per record that recall needs over long sessions. Known here from its abstract only. The record gives the author only as Anonymous.
- Ming Lian, *[Causal Optimal-Transport Attention: Positional Priors and Length Extrapolation](https://arxiv.org/abs/2611.01472)*, Theorem 5 and Lemma 13. For scores in `[-β, β]` with `β > 0`, Theorem 5 at `ρ = 0` bounds each causal softmax weight in row `i` by `e^{2β}/i`. Summing the diagonal gives an upper bound of order `log n`. For unit queries and keys in dimension `d ≥ 2` with scores `β⟨q_i,k_j⟩`, `sphere_bounds` and `causal_lookup_log_law` use a potential argument to sharpen the leading coefficient to `C`, giving an upper bound `C log n + O(1)` for `n ≥ 1` at fixed `d` and `β > 0`. Lemma 13 bounds the weight on distant keys for biases that decrease at least linearly with distance. For any natural `d` and `n`, unit queries and keys, `β > 0` and `c > 0`, `key_biases` adapts the geometric series argument of Lemma 13 to scores `β⟨q_i,k_j⟩ + c j`. It bounds the total between `n / (1 + e^{2β}/(e^c - 1))` and `n`. For fixed queries and keys, both the lower bound and the total tend to `n` as `c → ∞`.
- Niles Yang, *[Gaussian Self-Attention at Long Contexts: Sharp Rates, Score Rank, and Causal Masks](https://arxiv.org/abs/2611.40895)*, full text. Random Gaussian tokens under full and causal masks. No largest total over all queries and keys.
- Neil D. B. Bruce, *[Attention Sinks at Long Context: One Log-N Law for Retrieval and Abstention](https://doi.org/10.5281/zenodo.23541963)*, Theorem 4 and Proposition 7. With bounded scores, the number of distractors up to which one head can both retrieve and abstain. The logarithm is a score margin, not a number of lookups. Proposition 7 bounds the expected weight on a null option from below, for bounded, independent and identically distributed background scores. The lower bounds in `sphere_bounds`, `convex_bounds` and `unmasked_capacity` change its setting: every query equals its key, that key takes the place of the null, and the bound holds for some choice of keys. They would follow from Proposition 7 with keys drawn independently from the uniform law on the sphere, or from a measure of least energy on the convex set. The source does not state them. Lean proves them directly, with greedy keys.
- Noga Alon, Nicolò Cesa-Bianchi, Claudio Gentile, Shie Mannor, Yishay Mansour, Ohad Shamir, *[Nonstochastic Multi-Armed Bandits with Graph-Structured Feedback](https://arxiv.org/abs/1409.8428)*, Lemma 13. A logarithmic bound for the sum of 1/(1 + in-degree) over a directed graph, with twice its independence number as the constant.
- Khaled Eldowa, Emmanuel Esposito, Tommaso Cesari, Nicolò Cesa-Bianchi, *[On the Minimax Regret for Online Learning with Feedback Graphs](https://arxiv.org/abs/2305.15383)*, Lemma 1. A bound for undirected graphs by the independence number. It has no order of the vertices.
- Justin Y. Chen, Ying Feng, Piotr Indyk, Michael Kapralov, Ekaterina Kochetkova, Boris Prokhorov, *[Attention under Bounded Key-Query Similarity: Space Complexity and Transformer Anisotropy](https://arxiv.org/abs/2610.35020)*, Lemma 4. Total sensitivity relative to the full set of keys, not to the keys before a position.
- Lukas Haverbeck, Carmen Amo Alonso, Andres Felipe Posada-Moreno, Sebastian Trimpe, Marco Pavone, *[The risk of KV cache compression](https://arxiv.org/abs/2607.01520)*, Section 5.1. Compression risk under a causal mask. No count of lookups.
- Yuhe Sui, Jianing Zhang, Yingzhi Tang, *[Intrinsic Interaction Geometry Controls the Low-Rank Complexity of Softmax Attention](https://arxiv.org/abs/2608.28150)*, Open questions, item 5. Names a theorem for causal masks as an open question about low-rank complexity.
- Micah Adler, *[A Capacity-Based Rationale for Multi-Head Attention](https://arxiv.org/abs/2509.22840)*, arXiv:2509.22840. Total key dimension that attention needs to encode a graph. Known here from its abstract only.
- J. T. Kent, *[The infinite divisibility of the von Mises-Fisher distribution for all values of the parameter in all dimensions](https://doi.org/10.1112/plms/s3-35.2.359)*, Pages 359-384. A possible tool for a kernel square root on the sphere. The proof does not use it. The article was not opened.
- Tom Leinster, Mark W. Meckes, *[Maximizing Diversity in Biology and Beyond](https://arxiv.org/abs/1512.06314)*, Theorem 6.1. Symmetric similarity matrices. For a head without a mask on finitely many keys, with every query equal to its key, it bounds the total by the reciprocal of the least energy on these keys. For unit keys that is at most C. The bound by C is proved here by another argument in `unmasked_capacity`, for d >= 2, beta > 0 and n >= 1, also for unit queries different from the keys.
- Tom Leinster, Emily Roff, *[The maximum entropy of a metric space](https://arxiv.org/abs/1908.11184)*, Theorem 7.1. Relevant to a head without a mask when every query equals its key.
- Kunal Tyagi, *[Retrieval Capacity of Softmax Attention](https://doi.org/10.5281/zenodo.25639005)*, Theorem 2.1 and Proposition 2.2. The total for a head without a mask as the reciprocal of a Gaussian energy on compact convex sets. No causal mask. The Zenodo record gives the name Jay Tyagi.
- Tomáš Kocák, Gergely Neu, Michal Valko, *[Online learning with noisy side observations](https://arxiv.org/abs/2604.13740)*, Lemma 2. Bounds for sums over directed graphs, with a factor 2 and an independence number in place of C.
- Mengxiao Zhang, Yuheng Zhang, Haipeng Luo, Paul Mineiro, *[Near-Optimal First-Order Regret for Bandits with Feedback Graphs](https://arxiv.org/abs/2610.40861)*, Lemma 2.1. A graph bound of the same kind, with twice the independence number.
- Mengda Li, Jianfeng Yao, *[Spectral Degeneration of Self-Attention under Isotropic Score Geometry](https://arxiv.org/abs/2611.02778)*, Theorem 3. Causal attention with a diagonal score matrix. With equal diagonal scores s_i = beta the total is exp(beta) log n + O(1). It does not treat scores from unit queries and keys.
- Jun He, Deying Yu, *[Finite-Horizon Observability and Streaming Complexity of Softmax Attention](https://arxiv.org/abs/2612.10650)*, Corollary 2. Streaming approximation of softmax attention over a fixed dictionary of keys. No total of correct weights.
- Justin Y. Chen, Ying Feng, Piotr Indyk, Michael Kapralov, Ekaterina Kochetkova, Boris Prokhorov, *[Towards Tight Bounds for Streaming Attention](https://arxiv.org/abs/2606.07205)*, arXiv:2606.07205. Space bounds for streaming kernel density estimation and streaming attention. No total of correct weights.
- Mohamed Ben Ammar Chraiti, *[Sharp Lipschitz Constants for Full and Causal Self-Attention](https://doi.org/10.33774/coe-2026-brl0g)*, Theorem 6.1. Lipschitz constants of causal self-attention as sums over positions that grow like log N. No largest total of correct weights.

## Verification

```sh
lake build CausalAttentionLookupCapacityLogLaw Solution
lake env lean CausalAttentionLookupCapacityLogLaw/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/causal-lookup-capacity-is-c-log-n-o-1

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
