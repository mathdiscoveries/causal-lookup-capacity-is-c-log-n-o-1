# Proof

Notation is that of `target.md`. Write K(x,y) = exp(-(beta/2)|x-y|^2) for all x, y in R^d and h(x,z) = exp(-beta|x-z|^2).
For a probability measure mu let U^mu(x) = integral of K(x,y) dmu(y).

If the keys are unit vectors, then for **every** p in R^d (unit or not)

  K(p,k_j) = exp(-(beta/2)(|p|^2+1)) exp(beta <p,k_j>),

and the first factor does not depend on j. So a query p gives the same weights from the scores beta<p,k_j> as from
-(beta/2)|p-k_j|^2.

## Step 0. A Gaussian factorization

The identity |x-z|^2+|y-z|^2 = 2|z-(x+y)/2|^2 + |x-y|^2/2 gives two facts, with c0 = (2 beta/pi)^{d/2}:

(0.1) K(x,y) = c0 * integral over R^d of h(x,z) h(y,z) dz;

(0.2) sqrt(h(x,z) h(y,z)) = K(x,y)^{1/2} h((x+y)/2, z).

For (0.2), note that K(x,y)^{1/2} = exp(-(beta/4)|x-y|^2).

## Step 1. The potential-function lemma

**Lemma 1.** Let mu be a probability measure with compact support in R^d, and let E > 0 satisfy
E = double integral of K dmu dmu. Let k_1,...,k_n be points of R^d. Define

  g(z) = (sqrt(c0)/E) * integral of h(x,z) dmu(x), w = g^2, G_i(z) = sum_{j<=i} h(k_j,z), V_i = integral of w log G_i dz.

Then the integral of w is 1/E, every V_i is finite, and for every i >= 2 and **every p in R^d**

  V_i - V_{i-1} >= [K(p,k_i) / sum_{j<=i} K(p,k_j)] * (U^mu((p+k_i)/2) / E)^2.

*Proof.* By (0.1), the integral of g^2 is (1/E^2) times the double integral of K dmu dmu, which is 1/E. The function w has Gaussian decay
and |log G_i| grows at most quadratically, so V_i is finite.

Fix i >= 2 and put u(z) = h(k_i,z)/G_i(z), which lies in (0,1). Since G_{i-1} = G_i(1-u) and -log(1-u) >= u,

  V_i - V_{i-1} = integral of w (-log(1-u)) >= integral of w h(k_i,.)/G_i.

By the Cauchy-Schwarz inequality,

  (integral of g sqrt(h(p,.) h(k_i,.)))^2 <= (integral of w h(k_i,.)/G_i) * (integral of h(p,.) G_i).

By (0.1) the last factor is (1/c0) sum_{j<=i} K(p,k_j). By (0.2), Fubini and (0.1), with m = (p+k_i)/2,

  integral of g sqrt(h(p,.) h(k_i,.)) = K(p,k_i)^{1/2} * integral of g h(m,.) = K(p,k_i)^{1/2} U^mu(m) / (E sqrt(c0)).

Dividing gives the claim. QED

**Lemma 2 (total increase).** In Lemma 1, let (x,y) have the probability law K(x,y) dmu(x) dmu(y) / E, and let M = (x+y)/2. Then

  V_n - V_1 <= (1/E) [ log n + beta * Expectation(|M-k_1|^2) + d/4 ].

*Proof.* Since h <= 1, G_n <= n, so V_n <= (log n)/E. Also V_1 = -beta * integral of w(z)|z-k_1|^2 dz. By the
identity of Step 0,

  E w(z) = (c0/E) * double integral of h(x,z)h(y,z) dmu dmu = (1/E) * double integral of K(x,y) N_{(x+y)/2}(z) dmu(x) dmu(y),

where N_m(z) = c0 exp(-2 beta|z-m|^2) is the density of the Gaussian law with mean m and covariance I/(4 beta). So E w is the density of M + Z
with Z independent of M, of mean 0 and with Expectation(|Z|^2) = d/(4 beta). Hence -V_1 = (beta/E)(Expectation(|M-k_1|^2) + d/(4 beta)). QED

## Step 2. Upper bound on the sphere, with separate queries

Take mu = sigma, the uniform probability measure on S^{d-1}, and E = integral of K dsigma dsigma. By rotation invariance

(2.1) U^sigma(x) = E = e^{-beta} Phi_d(beta) = 1/C_d(beta) for **every unit vector x**.

Fix i >= 2, write k = k_i, let q = q_i satisfy |q| <= 1, and for p in R^d let

  a(p) = K(p,k)/sum_{j<=i} K(p,k_j) = 1 / sum_{j<=i} exp(beta <p, k_j-k>).

So A_ii = a(q).

**Lifting the query.** For lambda >= 0,

  <q+lambda k, k_j-k> = <q,k_j-k> + lambda(<k,k_j>-1) <= <q,k_j-k>,

because k and k_j are unit vectors. Hence a(q+lambda k) >= a(q) for every lambda >= 0. The vector q+lambda k is not normalized, and no
normalization is needed, because Lemma 1 allows every p in R^d.

**Choice of lambda.** The function s -> |q+sk| is continuous, is at most 2 at s = 1, and tends to infinity. So there is s >= 1 with
|q+sk| = 2. Put lambda = s-1 >= 0 and p = q+lambda k. Then (p+k)/2 = (q+sk)/2 is a **unit** vector, and (2.1) gives
U^sigma((p+k)/2) = E exactly.

Lemma 1 with this p gives

  V_i - V_{i-1} >= a(p) >= a(q) = A_ii (i >= 2).

Since A_11 = 1, summation gives T_n <= 1 + V_n - V_1. In Lemma 2 the vector M has |M| <= 1, and its law is invariant under rotations, so
Expectation(<M,k_1>) = 0 and Expectation(|M-k_1|^2) = 1 + Expectation(|M|^2) <= 2. Therefore

  T_n <= 1 + C_d(beta)(log n + 2 beta + d/4) = C_d(beta) log n + B(d,beta).

This is the upper bound in Theorem 1, for all d >= 2 and beta > 0, and for all queries with |q_i| <= 1.

*Remark.* Without the lift one needs U^sigma((q+k)/2) >= E at a midpoint inside the ball. That fails for some pairs when beta is large.
The lift moves the midpoint back to the sphere at no cost, so no inequality for a convolution square root on the sphere is needed.

## Step 3. Upper bound on a compact convex set

The energy I(mu) = double integral of K dmu dmu is weakly continuous on the weakly compact set of probability measures on X, so a minimizer mu*
exists. Its energy E = E(X) is positive. For x in X and 0 < t < 1, comparing mu* with (1-t)mu* + t delta_x gives
0 <= 2t(U^{mu*}(x)-E) + O(t^2). So

(3.1) U^{mu*} >= E on all of X.

The integral of U^{mu*} dmu* is E, and U^{mu*} is continuous, so

(3.2) U^{mu*} = E on the support of mu*.

Apply Lemma 1 with mu = mu* and p = q_i. Since X is convex, (q_i+k_i)/2 lies in X, and (3.1) gives V_i - V_{i-1} >= A_ii for i >= 2. So
T_n <= 1 + V_n - V_1. In Lemma 2 the point M lies in X, so |M-k_1| <= D. Hence T_n <= 1 + (log n + beta D^2 + d/4)/E(X).

## Step 4. Lower bounds, with q_i = k_i

Let mu be a probability measure with compact support Y such that U^mu = E on Y, where E = I(mu). This holds for mu = sigma on Y = S^{d-1} by
(2.1), and for mu = mu* on its support by (3.2). Choose points of Y greedily: x_1 is arbitrary, and x_i minimizes
P_{i-1}(x) = sum_{j<i} K(x,x_j) over Y. The minimum is at most the mean, so

  P_{i-1}(x_i) <= integral of P_{i-1} dmu = sum_{j<i} U^mu(x_j) = (i-1)E.

With q_i = k_i = x_i and K(x,x) = 1 we get A_ii = 1/(1+P_{i-1}(x_i)) >= 1/(1+(i-1)E). Since t -> 1/(1+tE) is decreasing,

  T_n >= sum_{i=1}^n 1/(1+(i-1)E) >= integral from 0 to n of dt/(1+tE) = log(1+nE)/E.

On the sphere E = 1/C_d(beta), which gives C_d(beta) log(1+n/C_d(beta)).

## Step 5. Conclusions

**The maxima exist.** Fix n >= 1. Each weight A_ii is a quotient of continuous functions of the queries and keys, and its denominator is a sum
of exponentials, hence positive. So T_n is continuous. In the definitions of S_n(d,beta) and S_n(X) the 2n-tuple (q_1,...,q_n,k_1,...,k_n) ranges
over a product of 2n copies of S^{d-1} or of X. When q_i = k_i is imposed for every i, T_n is a continuous function of (k_1,...,k_n), which ranges
over a product of n copies. These products are nonempty and compact, so the maxima S_n(d,beta), S_n^=(d,beta), S_n(X) and S_n^=(X) are attained.

Steps 2 and 4 prove the inequalities of Theorem 1, and Steps 3 and 4 prove those of Theorem 2. (The constraint q_i = k_i only shrinks the set of
configurations, which gives the middle inequalities.) Moreover log(1+nE)/E >= (log n + log E)/E. Write
the upper bounds as (log n + c)/E + 1, with c = 2 beta + d/4 and E = 1/C_d(beta) on the sphere, and c = beta D^2 + d/4 and E = E(X) on a
convex set. Then the upper bound minus the lower bound is at most (c - log E)/E + 1, so this difference is bounded independently of n. The limits and the O(1) statements follow. QED

**Corollary 3.** The first inequality is Theorem 1. Dividing by 1-eps gives n <= a log n + b. The tangent line of log at 2a gives
log n <= n/(2a) + log(2a) - 1, so n <= n/2 + a(log(2a)-1) + b. Rearranging gives the stated bound. QED

**Proposition 4.** For j < i the ratio A_ij/A_ii is exp(beta<q_i,k_j-k_i> - c(i-j)) <= e^{2 beta} e^{-c(i-j)}. Summing the geometric series
gives 1/A_ii <= 1 + e^{2 beta}/(e^c-1). Sum over i. QED

**The maxima exist.** For fixed n >= 1 the totals are continuous functions of the queries and keys, which range over a nonempty compact set
(a product of spheres, or of copies of X). So S_n, S_n^=, S_n(X), S_n^=(X) and the largest total without a mask are attained.

## Step 6. The head without a mask

Take mu = sigma and E = 1/C_d(beta) as in Step 2, unit queries q_1,...,q_n and unit keys k_1,...,k_n, and put G = sum_{j<=n} h(k_j,.).

*Upper bound.* Let a_i be the weight of query i on key i among all n keys. The lifting argument of Step 2, with all n keys in place of the
keys j <= i, gives p_i in R^d such that (p_i+k_i)/2 is a unit vector and K(p_i,k_i)/sum_{j<=n} K(p_i,k_j) >= a_i. The Cauchy-Schwarz step in the
proof of Lemma 1, with G in place of G_i, gives

  integral of w h(k_i,.)/G >= [K(p_i,k_i)/sum_{j<=n} K(p_i,k_j)] * (U^sigma((p_i+k_i)/2)/E)^2 >= a_i.

Summing over i, the left sides add up to the integral of w, which is 1/E = C_d(beta). So the sum of the a_i is at most C_d(beta).

*Lower bound.* Take the greedy points x_1,...,x_n of Step 4 and q_i = k_i = x_i. Then sum_{j<i} K(x_i,x_j) <= (i-1)E for every i, so the
double sum of K(x_i,x_j) over all i, j <= n is at most n + n(n-1)E. The weight of query i on key i is 1/R_i with R_i = sum_{j<=n} K(x_i,x_j), and the
Cauchy-Schwarz inequality gives sum_i 1/R_i >= n^2/(sum_i R_i) >= n/(1+(n-1)E). This tends to 1/E = C_d(beta). QED

## Step 7. The example of Remark 5

The angle from key j to query i is 1 + 4(i-j)/149. So the weight of query i on key i, i = 0,...,149, is 1/D_i with

  D_i = sum_{m=0}^{i} exp(20 (cos(1+4m/149) - cos 1)),

and T_150 = sum_i 1/D_i = 57.0924.... In the plane, Phi_2(20) = sum_{k>=0} 10^{2k}/(k!)^2, so C_2(20) = 11.1382... and
1 + C_2(20) log 150 = 56.8099.... These are finite computations with 150 cosines and exponentials and one rapidly convergent series.
