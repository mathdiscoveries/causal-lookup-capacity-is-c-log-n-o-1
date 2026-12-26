# Limits of this formalization

Notation is that of `README.md`: dimension `d ≥ 2`, inverse temperature `β > 0`, `n ≥ 1` lookups, the constant `C`, the additive
term `B = 1 + C (2β + d/4)`, and the largest totals `S_n` for unit queries and keys and `S_n^=` when every query equals its key.

## Nothing is assumed

No theorem in the library has a cited result as a hypothesis, and no claim of the finding was left out. The library has no
`sorry` and no `native_decide`. The proofs in `Challenge.lean` are placeholders by design. The proofs are in the library, which
`Solution.lean` imports.

## What the theorems leave open

- **The additive term.** `sphere_bounds` puts `S_n` between `C log(1+n/C)` and `C log n + B`. The best additive term is not
  determined. By `additive_term_one_fails` the bound `1 + C log n` fails in one case with separate queries.
- **Growth, not an identity.** `S_n / (C log n) → 1` holds for fixed `d` and `β`. It does not say that `S_n` equals `C log n` for any
  given `n`.
- **Unit keys.** The bounds on the sphere are for unit keys. `sphere_bounds` allows shorter queries in its upper bound, but no
  other norms of keys. For squared-distance scores the set `X` is nonempty, compact and convex. Other sets are not treated.
- **Key biases.** By `key_biases`, scores with a bias `c j` that grows along the sequence bring the total as close to `n` as one
  likes. So the law does not extend to such scores.
- **Attention in practice.** The theorems are about the largest total softmax weight in one head. They say nothing about whether
  training finds such queries and keys, or about the accuracy of a full model.

## Where Lean takes another route

- The written proof integrates logarithms against a weight and adds up the increments. Lean compares the logarithms at each
  point and integrates once.
- For compact convex sets, the potential of a least-energy measure is shown to be constant on a subset of full measure instead
  of the support.
- The power series of `Φ` comes from a recursion for the moments of a normalised Gaussian vector.
- The example with `n = 150` rests on inequalities between integers that the Lean kernel evaluates.

The details are in `sources/lean-proof.md`.
