# Search log

> This package omits the external scripts described here.

Claim: Does a causal mask raise the lookup capacity of a normalized attention head by exactly a factor log n?
Written with the external script (the literature-search skill).

## Restatements

Claim in its own terms: for every d >= 2 and beta > 0, S_n(d,beta) = max over unit q_i, k_i of sum_{i<=n} e^{beta<q_i,k_i>} / sum_{j<=i} e^{beta<q_i,k_j>} satisfies S_n <= C_d(beta) log n + B(d,beta) for all n, and S_n/log n -> C_d(beta) = e^beta/Phi_d(beta), also when q_i = k_i. Second part: the same with Gaussian scores on a compact convex X, constant 1/E(X).

- **A. Potential theory / minimal energy (sequential kernel sums).** Objects: positive definite kernel K(x,y) = e^{beta(<x,y>-1)} on S^{d-1} (diagonal 1); keys = points x_i of an infinite sequence; prefix potential U_i(x) = sum_{j<=i} K(x,x_j); T_n = sum_i 1/U_i(x_i) when q_i = k_i; Wiener energy E = min_mu double integral of K = 1/C_d(beta), attained by the uniform measure. Statement: for every sequence, sum_{i<=n} 1/U_i(x_i) <= log(n)/E + O(1), sharp for sequences whose prefixes equidistribute. Separate queries put an off-diagonal numerator K(q_i,x_i) and evaluate the potential at q_i. Exact for q_i = k_i; for separate queries it is the same formula with an extra free point per step.
- **B. Ordered Caro-Wei / Turan bounds and online learning with feedback graphs.** Objects: rounds or vertices i = 1..n in a fixed order; similarity weight w(i,j) in [0,1] replaces adjacency; 1 + (weighted back-degree of i) = U_i(x_i); 1/E = sup over mu of 1/(mu^T K mu), the Motzkin-Straus fractional independence number of the kernel. Statement: sum_i 1/(1 + d_i^-) <= alpha* log n + O(1). The graph lemma of the bandit literature is sum_i 1/(1+d_i^-) <= 2 alpha log(1+n/alpha) (search lead: the 0/1 kernel analogue; its constant and the fractional form have to be checked). Separate queries correspond to an asymmetric weight matrix, where the graph lemma's hypotheses may fail (search lead).

Search outcome per restatement:

- A: Google Scholar (keyed), query "sequence of points positive definite kernel sum of reciprocal prefix potentials logarithm minimal energy bound", 10 records: energy bounds for fixed configurations, none on the sequential ratio sum. arXiv query on greedy energy sequences: 0 records. A web search found greedy-sequence energy papers (arXiv:2604.14326, arXiv:2612.03754); only their search extracts were read, and those concern total energy or polarization of greedy sequences.
- B: CORE (keyed), query "online learning feedback graphs independence number similarity logarithmic bound", 10 records after four failed attempts (see Unavailable), all on feedback-graph regret, judged by title except arXiv:2305.15383. Also searched on Google Scholar (keyed, "bandits feedback graphs weighted similarity effective independence number sum probability ratio bound logarithmic", 10 records) and zbMATH ("feedback graphs bandits independence number", 2 records). Nearest: Lemma 13 of arXiv:1409.8428 and Lemma 1 of arXiv:2305.15383, both for 0/1 graphs. Neither specializes to the claim: the first has constant 2 alpha, the second has no order, and neither allows separate queries.
- Direct implication from the unmasked theorem was considered. Its proof multiplies A_ij by A_ji, and A_ji = 0 under the mask. Applying it to each block of new indices does not give the sharp constant, because one block can contribute more than its average share. No short derivation from a stated result was found.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T15:29:30Z | arxiv |  |  | all:"softmax attention" AND all:"causal" AND all:"capacity" | 3 | 3 | records/20261225T152930Z-arxiv-all-softmax-attention-and-all-causal-and.json |
| 2026-12-25T15:29:41Z | arxiv |  |  | abs:"attention" AND abs:"retrieval" AND abs:"unit sphere" AND abs:"capacity" | 0 | 0 | records/20261225T152941Z-arxiv-abs-attention-and-abs-retrieval-and-abs.json |
| 2026-12-25T15:30:00Z | hexagon |  |  | causal softmax attention lookup capacity logarithmic bound | 0 | 0 | records/20261225T153000Z-hexagon-causal-softmax-attention-lookup-capacity.json |
| 2026-12-25T15:30:01Z | hexagon |  |  | sum of kernel self-weight over prefix sums logarithm minimal energy | 0 | 0 | records/20261225T153001Z-hexagon-sum-of-kernel-self-weight-over-prefix-su.json |
| 2026-12-25T15:30:12Z | datacite |  |  | attention AND (lookup OR recall) AND softmax AND (capacity OR causal) | 91 | 10 | records/20261225T153012Z-datacite-attention-and-lookup-or-recall-and-softm.json |
| 2026-12-25T15:30:14Z | oeis |  |  | modified Bessel function exp(1)/BesselI(0,1) | 0 | 0 | records/20261225T153014Z-oeis-modified-bessel-function-exp-1-besseli-0.json |
| 2026-12-25T15:30:15Z | zbmath |  |  | softmax attention capacity |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T15:30:40Z | scholar |  | novelty | sequence of points positive definite kernel sum of reciprocal prefix potentials logarithm minimal energy bound |  | 10 | records/20261225T153040Z-scholar-sequence-of-points-positive-definite-ker.json |
| 2026-12-25T15:30:46Z | scholar |  | novelty | causal softmax attention retrieval capacity unit keys logarithmic in context length upper bound |  | 10 | records/20261225T153046Z-scholar-causal-softmax-attention-retrieval-capac.json |
| 2026-12-25T15:30:49Z | arxiv |  |  | abs:"attention" AND abs:"causal mask" AND abs:"logarithmic" | 1 | 1 | records/20261225T153049Z-arxiv-abs-attention-and-abs-causal-mask-and-ab.json |
| 2026-12-25T15:30:51Z | arxiv |  |  | abs:"feedback graphs" AND abs:"similarity" AND abs:"independence number" | 0 | 0 | records/20261225T153051Z-arxiv-abs-feedback-graphs-and-abs-similarity-a.json |
| 2026-12-25T15:30:57Z | datacite |  |  | softmax AND attention AND (lookup OR retrieve OR recall) AND keys AND sphere | 2 | 2 | records/20261225T153057Z-datacite-softmax-and-attention-and-lookup-or-retr.json |
| 2026-12-25T15:31:34Z | arxiv |  |  | abs:"softmax" AND abs:"causal masks" AND abs:"sharp" | 1 | 1 | records/20261225T153134Z-arxiv-abs-softmax-and-abs-causal-masks-and-abs.json |
| 2026-12-25T15:31:55Z | arxiv |  |  | abs:"greedy" AND abs:"energy" AND abs:"kernel" AND abs:"sequence" AND abs:"sphere" AND abs:"potential" | 0 | 0 | records/20261225T153155Z-arxiv-abs-greedy-and-abs-energy-and-abs-kernel.json |
| 2026-12-25T15:32:15Z | hexagon |  |  | softmax attention | 3 | 3 | records/20261225T153215Z-hexagon-softmax-attention.json |
| 2026-12-25T15:32:16Z | hexagon |  |  | von Mises-Fisher infinitely divisible | 0 | 0 | records/20261225T153216Z-hexagon-von-mises-fisher-infinitely-divisible.json |
| 2026-12-25T15:32:26Z | datacite |  |  | Kent AND (Mises OR divisibility) | 30 | 10 | records/20261225T153226Z-datacite-kent-and-mises-or-divisibility.json |
| 2026-12-25T15:32:37Z | zbmath |  |  | infinite divisibility von Mises-Fisher distribution | 2 | 2 | records/20261225T153237Z-zbmath-infinite-divisibility-von-mises-fisher-d.json |
| 2026-12-25T15:32:39Z | zbmath |  |  | feedback graphs bandits independence number | 2 | 2 | records/20261225T153239Z-zbmath-feedback-graphs-bandits-independence-num.json |
| 2026-12-25T15:32:44Z | oeis |  |  | BesselI(0,1) | 10+ | 10 | records/20261225T153244Z-oeis-besseli-0-1.json |
| 2026-12-25T15:33:54Z | scholar |  | novelty | bandits feedback graphs weighted similarity effective independence number sum probability ratio bound logarithmic |  | 10 | records/20261225T153354Z-scholar-bandits-feedback-graphs-weighted-similar.json |
| 2026-12-25T15:33:57Z | openalex |  |  | causal attention retrieval capacity softmax kernel energy logarithmic | 212 | 10 | records/20261225T153357Z-openalex-causal-attention-retrieval-capacity-soft.json |
| 2026-12-25T15:39:35Z | arxiv |  |  | abs:"softmax attention" AND abs:"sensitivity" AND abs:"online" | 1 | 1 | records/20261225T153935Z-arxiv-abs-softmax-attention-and-abs-sensitivit.json |
| 2026-12-25T15:39:36Z | arxiv |  |  | abs:"attention" AND abs:"lookup" AND abs:"capacity" AND abs:"softmax" | 1 | 1 | records/20261225T153936Z-arxiv-abs-attention-and-abs-lookup-and-abs-cap.json |
| 2026-12-25T15:41:20Z | core |  | novelty | online learning feedback graphs independence number similarity logarithmic bound | 29215527 | 10 | records/20261225T154120Z-core-online-learning-feedback-graphs-independ.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | doi:10.5281/zenodo.25112268 | Sharp Support and Memory Bounds for Weighted Softmax Attention | relative | Proposition 4: 'the maximum of S is the reciprocal of the minimum of ER over probabilities supported on at most n points of K'; proof uses 'the arithmetic-geometric mean inequality on the two orders of each pair'. Every row is normalized over all keys; versions 1.0 and 1.1 contain no causal mask statement. |
| C2 | web | doi:10.5281/zenodo.25261502 | The Memory Cost of Reliable Multi-Query Recall | relative | 'For noisy spherical keys and random payloads, long sessions require more bits per record than single-query recall.' Bits for causal recall strategies, not the sum of correct-key weights under a mask. |
| C3 | arxiv | arXiv:2611.40895 | Gaussian Self-Attention at Long Contexts: Sharp Rates, Score Rank, and Causal Masks | relative | 'We study one attention head on a shared context of n i.i.d. Gaussian tokens in fixed dimension, under full and causal masks.' Random tokens and pooled error, no worst-case sum of A_ii. |
| C4 | openalex | doi:10.5281/zenodo.23541963 | Attention Sinks at Long Context: One Log-N Law for Retrieval and Abstention | relative | Abstract: 'With bounded scores both leads must grow like log N'. The log N is a score margin, not the number of causal lookups. Abstract read, not the full text. |
| C5 | web | arXiv:1409.8428 | Nonstochastic Multi-Armed Bandits with Graph-Structured Feedback | relative | Lemma 13: sum_i 1/(1+d_i^-) <= 2 alpha ln(1+K/alpha), alpha the independence number of a directed graph. A 0/1 analogue with factor 2; no weighted kernel, no separate queries, no constant C_d(beta). |
| C6 | scholar | arXiv:2305.15383 | On the Minimax Regret for Online Learning with Feedback Graphs | relative | Lemma 1: 'any undirected graph', sum_{v in U} p(v)^{1+b}/sum_{u in N_G(v)} p(u) <= alpha^{1-b}. At b = 0 this is the unmasked 0/1 bound; it has no ordering. |
| C7 | web | arXiv:2610.35020 | Attention under Bounded Key-Query Similarity: Space Complexity and Transformer Anisotropy | relative | Lemma 4 (Total sensitivity bound): sum sigma_i <= exp(min{h-l, (R^2+h)/2}). Sensitivities relative to the full key set, not to prefixes. |
| C8 | web | arXiv:2607.01520 | The risk of KV cache compression | relative | Section 5.1: 'In causally masked prefill, token t may attend only to the prefix'. Compression risk under the mask, no lookup count. |
| C9 | web | arXiv:2608.28150 | Intrinsic Interaction Geometry Controls the Low-Rank Complexity of Softmax Attention | relative | Open questions, item 5: 'a theorem for full row-dependent causal masks.' |
| C10 | web | arXiv:2611.01472 | Causal Optimal-Transport Attention: Positional Priors and Length Extrapolation | relative | Theorem 5: 'If \|S/eps\| <= B, then for all j <= t' P_tj <= (e^{2B}/t)^{1-rho}. At rho = 0, summing gives only the order e^{2B} log n, a constant far from C_d(beta), and no lower bound. |
| C11 | web | arXiv:2509.22840 | A Capacity-Based Rationale for Multi-Head Attention | relative | Search extract: capacity in total key dimension for random near-orthogonal embeddings; no causal log n law. Extract read, not the full text. |
| C12 | zbmath | doi:10.1112/plms/s3-35.2.359 | The infinite divisibility of the von Mises-Fisher distribution for all values of the parameter in all dimensions | relative | Read through arXiv:2301.03870, Remark 17 and after: 'Kent (1977) showed that MF*_d(rho) is o_d-infinitely divisible.' A tool for the kernel square root; it says nothing on attention or on the affinity inequality. |

## Web searches (not run through litsearch)

All on 2026-12-25 with the WebSearch tool; the outcome column gives what mattered.

| topic of query | outcome |
|---|---|
| Zenodo 25112268, softmax lookup capacity, unit queries and keys | related capacity papers, no causal law |
| causal mask, number of retrievable keys, log n, unit norms | arXiv:2509.22840 and others, no causal law |
| feedback graph lemma, sum 1/(1+in-degree) | arXiv:1409.8428 |
| Zenodo 2026, causal mask, log n lookups, kernel energy, potential function | Zenodo 23541963, arXiv:2611.40895 |
| von Mises-Fisher infinite divisibility, convolution root; Kent 1977 | arXiv:2301.03870; Kent record |
| online sensitivity sums for kernels and attention | no matching result |
| kernel pigeonhole sums over sequences | order bounds in kernel reinforcement learning, extracts only |
| causal diagonal weights, dilution, log context length | arXiv:2611.01472, arXiv:2610.24133 |
| sequential kernel energy ratio sums | greedy-sequence energy papers, extracts only |
| back-degree sums, fractional independence number | no matching result |

Direct Zenodo API: five queries (causal lookup capacity, causal mask with energy, online sensitivity, log n with prefix and kernel, lookup capacity) gave three records in all, irrelevant by title. OpenAlex lists one work citing 10.5281/zenodo.25112268 and none citing 10.5281/zenodo.25261502.

## Unavailable

- core: the external script exit 4 at 2026-12-25T15:30:44Z: "request failed: HTTP 500: Azure search failed with status code: 400. Error context: code=InvalidRequestParameter, message=Failed to parse query string at line 1, column 105. See https://aka.ms/azure-search-full-query for suppo (X-RateLimit-Retry-After: 2026-12-25T15:30:44+0000)"
- core: the external script exit 4 at 2026-12-25T15:31:33Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T15:32:32+0000)"
- core: the external script exit 4 at 2026-12-25T15:33:53Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T15:34:53+0000)"
- core: the external script exit 4 at 2026-12-25T15:40:25Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T15:41:25+0000)"

## Not searched

- Semantic Scholar: the one query stayed behind a shared rate gate for minutes and was stopped by hand; no result.
- Print monographs on potential theory and energy (chapters on capacities and sequential constructions) and unindexed seminar notes.
- Kent 1977 full text (journal copy not opened); its statement was read through arXiv:2301.03870. It is a tool here, not a candidate for the claim.
- Full texts of Zenodo 23541963 and arXiv:2509.22840; only the abstract or search extracts were read.
- arXiv works 2606.07205, 2611.38381, 2609.06327 and 2605.05602 were downloaded and searched by keyword (causal, prefix, sensitivity), not read in full. The IEEE paper 10.1109/isit62367.2026.11653946, the Hopfield paper 10.52202/079017-2259 and the coreset paper of Braverman et al. were seen only as reference records or abstracts.

## Works read later

| source | title | relation to the claims |
|---|---|---|
| arXiv:1512.06314 | Maximizing Diversity in Biology and Beyond | Theorem 6.1 concerns symmetric similarity matrices. For q_i = k_i it gives the bound 1/E for a head without a mask on a finite set of keys. It does not cover the triangular matrix of a causal mask or separate queries. |
| arXiv:1908.11184 | The maximum entropy of a metric space (Leinster, Roff) | Theorem 7.1 and Example 8.5 are cited for the case q_i = k_i of the head without a mask. |
| doi:10.5281/zenodo.25639005 | Retrieval Capacity of Softmax Attention (Tyagi) | Theorem 2.1 and Proposition 2.2 express the total for a head without a mask as the reciprocal of a Gaussian energy on compact convex Euclidean sets. No causal mask. |
| arXiv:2604.13740 | Online learning with noisy side observations | Lemmas 2 and 3 bound sums over directed graphs, with a factor 2 and an independence number in place of C. |
| arXiv:2610.40861 | Near-Optimal First-Order Regret for Bandits with Feedback Graphs | Lemma D.1 is a graph bound of the same kind, with a factor 2 alpha. |
| arXiv:2611.02778 | Spectral Degeneration of Self-Attention under Isotropic Score Geometry | Theorem 3 treats causal attention with a diagonal score matrix. There a constant diagonal score beta gives e^beta log n + O(1). It does not treat scores from unit queries and keys. |
| arXiv:2612.10650 | Finite-Horizon Observability and Streaming Complexity of Softmax Attention | Corollary 2 concerns cyclic streams over a fixed orthogonal key dictionary. |
| arXiv:2606.07205 | Towards Tight Bounds for Streaming Attention | Space bounds for streaming kernel density estimation. They give weaker forms of the causal law, not the constant C for fixed d. |
