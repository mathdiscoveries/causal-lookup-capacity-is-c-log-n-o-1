# Target: the causal lookup capacity of a softmax head is C log n + O(1)

## Summary

In a decoder attention head, query i sees only keys 1 to i and should put its softmax weight on key i. How large can the total correct weight over n lookups be? For unit queries and keys at inverse temperature beta, we prove that the maximum is C log n + O(1), where C is the exact limit without the mask. This holds in every dimension d >= 2 and for every beta > 0. Reordering the keys or using queries different from the keys cannot improve C.

Here d and beta are fixed, n -> infinity, there are no key biases, and the O(1) depends on d and beta. The constant is C = C_d(beta) = e^beta / Phi_d(beta), defined below. The factor log n is a statement about growth: the masked maximum divided by C log n tends to 1. It is not an identity at finite n.

## Setting on the sphere

Let d >= 2, beta > 0, n >= 1. Let q_1,...,q_n and k_1,...,k_n be unit vectors in R^d. For j <= i put

  A_ij = exp(beta <q_i,k_j>) / sum_{l=1}^{i} exp(beta <q_i,k_l>),

and A_ij = 0 for j > i. Let T_n = sum_{i=1}^n A_ii.

- S_n(d,beta) is the maximum of T_n over all unit q_i, k_i, with no relation assumed between queries and keys.
- S_n^=(d,beta) is the maximum of T_n when q_i = k_i is imposed for every i.
- Phi_d(beta) is the average of exp(beta <x,y>) over y uniform on S^{d-1} (it does not depend on the unit vector x).
- C_d(beta) = e^beta / Phi_d(beta).
- B(d,beta) = 1 + C_d(beta) (2 beta + d/4).

log is the natural logarithm.

## Theorem 1 (sphere)

For every d >= 2, beta > 0 and n >= 1,

  C_d(beta) log(1 + n/C_d(beta)) <= S_n^=(d,beta) <= S_n(d,beta) <= C_d(beta) log n + B(d,beta).

Consequently S_n(d,beta) / log n -> C_d(beta) and S_n^=(d,beta) / log n -> C_d(beta) as n -> infinity, and
S_n(d,beta) = C_d(beta) log n + O(1) with d and beta fixed. The upper bound also holds when the queries are allowed to be any
vectors with |q_i| <= 1, the keys still being unit vectors.

So the headline law is true for all d >= 2 and beta > 0. It has no counterexample, for any order of the keys and
any choice of separate unit queries.

## Setting on a convex set

Let d >= 1, beta > 0, and let X be a nonempty compact convex subset of R^d with diameter D. Let q_i, k_i range over X and let

  A_ij = exp(-(beta/2)|q_i-k_j|^2) / sum_{l=1}^{i} exp(-(beta/2)|q_i-k_l|^2) for j <= i, and A_ij = 0 for j > i.

Let T_n = sum_i A_ii, let S_n(X) be its maximum, and let S_n^=(X) be its maximum when q_i = k_i for all i. Let E(X) be the
minimum over Borel probability measures mu on X of the double integral of exp(-(beta/2)|x-y|^2) dmu(x) dmu(y).

## Theorem 2 (compact convex sets)

For every such X, every beta > 0 and every n >= 1,

  log(1 + n E(X)) / E(X) <= S_n^=(X) <= S_n(X) <= (log n + beta D^2 + d/4) / E(X) + 1.

Consequently S_n(X) = log(n)/E(X) + O(1) as n -> infinity with X and beta fixed, and the same holds for S_n^=(X).

## Corollary 3 (context length)

In the sphere setting let 0 <= eps < 1. If T_n >= (1-eps) n, then

  (1-eps) n <= C_d(beta) log n + B(d,beta),

and therefore n <= 2a (log(2a) - 1) + 2b, where a = C_d(beta)/(1-eps) and b = B(d,beta)/(1-eps).

## Proposition 4 (key biases must be excluded)

In the sphere setting replace the score beta <q_i,k_j> by beta <q_i,k_j> + c j with c > 0. Then for all unit q_i, k_i,

  T_n >= n / (1 + e^{2 beta}/(e^c - 1)),

which tends to n as c -> infinity.

## The head without a mask

In the sphere setting let every query see all n keys, so that the weight of query i on key i is
exp(beta <q_i,k_i>) / sum_{l=1}^{n} exp(beta <q_i,k_l>). The least upper bound of the sum of these weights, over all n and all unit queries and keys, is exactly C_d(beta).
For every n >= 1 no choice of unit queries and keys exceeds C_d(beta), and some unit keys with q_i = k_i reach at least n / (1 + (n-1)/C_d(beta)), which tends to C_d(beta) as n -> infinity.

This is known from earlier work (see `litsearch.md`). It is proved here again, by the method of Theorem 1, because it says what C is.

## Remark 5 (the additive term cannot be 1)

For d = 2, beta = 20 and n = 150, take the keys at angles 4i/149 (i = 0, ..., 149) and each query 1 radian ahead of its key. Then T_n is about 57.092, while 1 + C_d(beta) log n is about 56.810. So the bound T_n <= 1 + C_d(beta) log n fails for separate unit queries and keys.
