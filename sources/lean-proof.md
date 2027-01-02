# The Lean proof beside the written proof

This file goes through `proof.md` from the notation to Step 7. For each lemma or separate argument it names the Lean
theorem that proves it, or the one that replaces it. "Replaced" means that Lean proves something else that is enough for
the same purpose, and the entry says what. All names are in the namespace `CausalAttentionLookupCapacityLogLaw`. The last
column gives the file in the folder of the same name.

**Notation.** `Vec d` is `ℝ^d`. `gaussKernel β x y` is `K(x,y) = e^{-(β/2)|x-y|²}`, and `capacityConst d β` is `C`.
`bump β x z` is `√c₀ h(x,z)`, so `bump β x z ^ 2` is the density of the Gaussian law with mean `x` and covariance `I/(4β)`.
`mid x y` is `(x+y)/2`. For a Borel probability measure `μ` on `ℝ^d`, `potential β μ` is `U^μ`, `energy β μ` is
`∬ K dμ dμ`, and `root β μ z = ∫ bump β x z dμ(x)`. With `E = energy β μ`, `root β μ` is `E g`, so `root²` is `E² w`.
`sphereLaw d` is `σ`, as a measure on `ℝ^d`.
In this file `β > 0` unless an entry says otherwise. Entries about the sphere hold for every `d ≥ 1` unless they say
`d ≥ 2`. The other entries hold for every `d`, also `d = 0`. Positions are counted from `1` here and from `0` in Lean.

## Where the routes differ

1. **The integrals `V_i`.** The written proof adds up the increments `V_i - V_{i-1}` of integrals of `w log G_i`. Lean compares
   the logarithms at each point `z` first and then integrates once, so no `V_i` is defined and none has to be shown finite.
   No compact support of `μ` is needed for this. The second moment that Lemma 2 needs is a hypothesis of
   `sum_potential_ratio_le`, and it is proved where the theorem is used.
2. **The Cauchy–Schwarz inequality.** Lean gets it from the fact that the integral of the square of a difference is
   nonnegative. This avoids square roots.
3. **The support of the minimiser.** The written proof has `U = E` on the support of `μ*`. Lean has it on a subset of `X` of full
   measure, which is enough to choose keys.
4. **The second moment on the sphere.** The written proof uses the invariance of the law of `M`. Lean bounds
   `|M-k|²` by `2 - ⟨x,k⟩ - ⟨y,k⟩` for unit vectors `x`, `y` and `k`, and integrates against `K dσ dσ`.
5. **The first variation.** The written proof lets `t` tend to `0`. Lean uses the exact energy along the segment and one value
   of `t`.
6. **The comparison of a sum with an integral.** Lean compares `1/(1+iE)` with a difference of logarithms for each `i` and adds
   up. No integral over `t` appears.
7. **The series of `Φ_2`.** The written proof states it. Lean proves the power series of `Φ_d` for every `d ≥ 1` from a recursion for
   the moments of a normalised Gaussian vector.

## Notation and Step 0

| Written proof | Lean | Status | File |
|---|---|---|---|
| For unit keys, a query `p` in `ℝ^d` gets the same weights from both kinds of scores | `gaussKernel_unit` and `ratio_unit`, for every real `β` and every `p` | proved | `Sphere.lean` |
| The identity for `\|x-z\|² + \|y-z\|²` | `norm_sq_sub_add` | proved | `Bump.lean` |
| (0.1) | `integral_bump_mul_bump` | proved | `Bump.lean` |
| (0.2) | `bump_mul_bump`: `bump x z · bump y z = K(x,y) · bump (mid x y) z²`, which is the square of (0.2) times `c₀` | replaced | `Bump.lean` |

## Step 1

| Written proof | Lean | Status | File |
|---|---|---|---|
| Lemma 1, the integral of `w` is `1/E` | `integral_root_sq`: `∫ root² = E` | proved | `Potential.lean` |
| Lemma 1, every `V_i` is finite | Not needed, by item 1. `integrable_root_sq_ratio` and `integral_root_sq_mul_dist` give the integrals that Lean uses | replaced | `Potential.lean` |
| Lemma 1, `-log(1-u) ≥ u` and the sum of the increments | `sum_ratio_le_log`: `Σ_{i=2}^{n} w_i/(w_1+…+w_i) ≤ log(w_1+…+w_n) - log w_1` for positive numbers, used at each point `z` | replaced | `Potential.lean` |
| Lemma 1, the integral of `g h(m,·)` | `integral_root_mul_bump` | proved | `Potential.lean` |
| Lemma 1, the lower bound with `(U((p+k_i)/2)/E)²`, for every `p` | `potential_ratio_le`: `U(mid p k_i)² K(p,k_i)/Σ_{j∈J} K(p,k_j) ≤ ∫ root² h(k_i,·)/Σ_{j∈J} h(k_j,·)`, for every finite set `J` of positions that contains `i` | proved, with the right side in place of `V_i - V_{i-1}` | `Potential.lean` |
| Lemma 2, `E w` is a mixture of Gaussian densities | `root_sq` and `integral_bump_mul_bump_mul_dist`: the second moment of each term of the mixture | proved | `Potential.lean`, `Bump.lean` |
| Lemma 2, the Gaussian law has second moment `d/(4β)` | `integral_bump_zero_sq_mul_norm`, and `integral_bump_sq_mul_dist` about any point | proved | `Bump.lean` |
| Lemma 2, the value of `-V_1` | `integral_root_sq_mul_dist` | proved | `Potential.lean` |
| Lemma 2, the total increase | `sum_potential_ratio_le`: if `U ≥ E` at the midpoints of `p_i` and `k_i`, and `∬ K \|mid x y - k_1\|² dμ dμ` exists and is at most `R E`, then `Σ_{i=2}^{n} K(p_i,k_i)/Σ_{j≤i} K(p_i,k_j) ≤ (log n + βR + d/4)/E` | replaced | `Potential.lean` |

## Step 2

| Written proof | Lean | Status | File |
|---|---|---|---|
| (2.1) | `potential_sphereLaw`, and `energy_sphereLaw` for the energy, both for every real `β`. The average that defines `Φ` does not depend on the unit vector by `sphereMean_eq_Phi` | proved | `Sphere.lean`, `SphereLaw.lean` |
| Lifting the query: `a(q+λk) ≥ a(q)` | `weight_le_lift`, for every `q`, `λ ≥ 0` and unit keys | proved | `Sphere.lean` |
| The choice of `λ` | `exists_lift`, for `\|q\| ≤ 1` and a unit vector `k` | proved | `Sphere.lean` |
| `E⟨M,k_1⟩ = 0` and `E\|M-k_1\|² ≤ 2` | `second_moment_sphereLaw`: `∬ K \|mid x y - k\|² dσ dσ ≤ 2E` for a unit vector `k`, from `integral_uniform_inner_self` and item 4 | replaced | `Sphere.lean`, `SphereLaw.lean` |
| `T_n ≤ C log n + B(d,β)` for `\|q_i\| ≤ 1` | `causalTotal_le`, for `n ≥ 1`, `\|q_i\| ≤ 1` and unit keys. `A_11 = 1` is a step inside it | proved | `Sphere.lean` |
| The remark: without the lift the bound at the midpoint fails for some pairs when `β` is large | `exists_midpoint_potential_lt`: for every unit vector `k` there is `β₀ > 0` such that for all `β ≥ β₀` the potential of `σ` at the midpoint of `-k` and `k` is less than the energy | proved | `Remark.lean` |

## Step 3

`X` is a nonempty compact subset of `ℝ^d`, and it is convex where the entry says so.

| Written proof | Lean | Status | File |
|---|---|---|---|
| A minimiser exists | `isLeast_minEnergy`, from the compactness of the space of probability measures on `X`. `energy_map` writes the energy as an integral over `X × X` | proved | `EnergyMin.lean` |
| `E(X) > 0` | `minEnergy_pos` | proved | `ConvexSet.lean` |
| (3.1) | `exists_minimizer`, from `energy_segment` with one value of `t` | proved another way | `EnergyMin.lean` |
| (3.2) | `exists_minimizer`: `U = E(X)` on a subset of `X` whose complement has measure `0` | replaced | `EnergyMin.lean` |
| `(q_i+k_i)/2` and `M` lie in `X` | `mid_mem`, for convex `X` | proved | `ConvexSet.lean` |
| `T_n ≤ 1 + (log n + βD² + d/4)/E(X)` | `distTotal_le`, for convex `X` and `n ≥ 1` | proved | `ConvexSet.lean` |

## Step 4

| Written proof | Lean | Status | File |
|---|---|---|---|
| The greedy choice and `P_{i-1}(x_i) ≤ (i-1)E` | `exists_greedy`, for a Borel probability measure `μ` on `ℝ^d` and a set `Y` whose complement has measure `0` and on which `U = E`. Each point has a kernel sum at most the mean; it need not be a minimiser | replaced | `Greedy.lean` |
| `Σ 1/(1+(i-1)E) ≥ log(1+nE)/E` | `log_step_le` and `log_le_sum`, for `E > 0` | proved another way | `Greedy.lean` |
| `T_n ≥ log(1+nE)/E` for `q_i = k_i = x_i` | `exists_distTotal_ge`, for `μ` and `Y` as above and `E > 0` | proved | `Greedy.lean` |
| The sphere | `exists_unit_keys` | proved | `Sphere.lean` |

## Step 5

| Written proof | Lean | Status | File |
|---|---|---|---|
| The inequalities of Theorem 1 | `sphere_bounds`, for `d ≥ 2` and `n ≥ 1` | proved | `Main.lean` |
| The inequalities of Theorem 2 | `convex_bounds`, for nonempty compact convex `X` and `n ≥ 1` | proved | `ConvexSet.lean` |
| `log(1+nE)/E ≥ (log n + log E)/E` | `log_lower`, for `n ≥ 1`, written with `C = 1/E > 0` | proved | `Limits.lean` |
| The upper bound minus the lower bound is at most `(c - log E)/E + 1` | No theorem states this difference. Lean bounds the distance of the maxima from `C log n`, with `C = 1/E`, instead: `abs_sub_le_of_bounds` gives `\|a - L\| ≤ \|A\| + \|C log C\|` for real numbers with `L - C log C ≤ a ≤ L + A`. It is used for `n ≥ 1` with `L = C log n` and `A = c/E + 1`, for `a = S_n` and `a = S_n^=` on the sphere with `d ≥ 2`, and for `a = S_n(X)` and `a = S_n^=(X)` on a nonempty compact convex `X` | replaced | `Limits.lean`, `Main.lean` |
| The limits and the `O(1)` statements | `abs_sub_le_of_bounds` and `tendsto_div_log`, then `sphere_asymptotics` for `d ≥ 2` and `convex_asymptotics` for nonempty compact convex `X` | proved | `Limits.lean`, `Main.lean` |
| Corollary 3 | `le_of_le_log` for the tangent line, then `context_length_limit`, for `d ≥ 2`, `n ≥ 1`, `0 ≤ ε < 1`, unit queries and unit keys | proved | `Limits.lean`, `Main.lean` |
| Proposition 4, the bound for one row | `inner_sub_le`, `sum_exp_neg_le` and `biased_weight_mem`, for `c > 0`, unit queries and unit keys | proved | `Bias.lean` |
| Proposition 4, the sum and the limit | `biasedTotal_mem` for `c > 0`, `tendsto_bias_bound`, and `key_biases` | proved | `Bias.lean` |
| The maxima exist | `isGreatest_causalMax`, `isGreatest_tiedMax` and `isGreatest_unmaskedMax` for unit vectors, `isGreatest_distMax` and `isGreatest_tiedDistMax` for nonempty compact `X` | proved | `Attained.lean` |

## Step 6

| Written proof | Lean | Status | File |
|---|---|---|---|
| The upper bound | `sum_potential_ratio_univ_le`, for any Borel probability measure with `U ≥ E` at the midpoints of `p_i` and `k_i`, and `unmaskedTotal_le`, for `\|q_i\| ≤ 1` and unit keys | proved | `Potential.lean`, `Sphere.lean` |
| The double sum is at most `n + n(n-1)E` | `exists_greedy`, its second estimate | proved | `Greedy.lean` |
| The lower bound | `exists_distTotal_ge` and `exists_unit_keys`, for `n ≥ 1` | proved | `Greedy.lean`, `Sphere.lean` |
| The lower bound tends to `C` | `tendsto_unmasked_lower`, for `C > 0` | proved | `Limits.lean` |
| Both bounds together, and the least upper bound | `unmasked_capacity` for `n ≥ 1`, and `causal_lookup_log_law`, both for `d ≥ 2` | proved | `Main.lean` |

## Step 7

Here `d = 2`, `β = 20` and `n = 150`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| `T_150` as a sum of `1/D_i` | `inner_circlePoint` and `causalTotal_arc`, with `e^{20(cos(1+4m/149)+1)}` in place of `e^{20(cos(1+4m/149)-cos 1)}` in numerator and denominators | proved | `Example.lean` |
| `T_150 = 57.0924…` | `arc_total_mem`: the total lies between `57.092412` and `57.092413`. The exponentials come from integer bounds that the kernel evaluates, in `exp_cos_mem` | proved | `Example.lean`, `Numerics.lean` |
| The series of `Φ_2(20)` | `hasSum_Phi` for `d ≥ 1` and every real argument, then `Phi_two_series` | proved | `SphereLaw.lean`, `Example.lean` |
| `C_2(20) = 11.1382…` | A step inside `one_add_const_mem`: `11.138299 ≤ C_2(20) ≤ 11.1383` | proved | `Example.lean` |
| `1 + C_2(20) log 150 = 56.8099…` | `one_add_const_mem`: the number lies between `56.8099` and `56.8101` | proved up to this error | `Example.lean` |
| The comparison in Remark 5 | `additive_term_one_fails` | proved | `Example.lean` |

## The compared theorems

| Theorem in `Challenge.lean` | File |
|---|---|
| `causal_lookup_log_law`, `sphere_mean_constant`, `unmasked_capacity`, `sphere_bounds`, `sphere_asymptotics`, `convex_asymptotics`, `context_length_limit` | `Main.lean` |
| `convex_bounds` | `ConvexSet.lean` |
| `key_biases` | `Bias.lean` |
| `additive_term_one_fails` | `Example.lean` |

The reordering of the keys in `causal_lookup_log_law` is the upper bound for all unit keys, applied to the reordered keys.
`Gauss.lean`, `SphereMoments.lean`, `SphereExp.lean` and most of `SphereLaw.lean` are adapted from the package
"Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys" (not published) by the same author.
