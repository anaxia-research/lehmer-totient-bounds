# lehmer-totient-bounds

Lean 4 formalization accompanying the paper
*Lehmer's Totient Problem and Its Closure Ladder*
by Deep Bhattacharjee, Ushashi Bhattacharya and Catherine Demetriades (version 3 of Preprints 202612.1563,
28 December 2026). Version 2 (18 December 2026) was titled *Proof of Lehmer's Totient Problem in Positive
Characteristic, with Prime-Factor Bounds for Integers*, and version 1 *Lehmer's Totient Problem for Integers
and Ideals*.

The paper is published on alphaXiv (29 December 2026):
[alphaxiv.org/abs/2612.lehmers-totient-problem-closure-ladder](https://www.alphaxiv.org/abs/2612.lehmers-totient-problem-closure-ladder),
doi:[10.83249/8dpw-q370](https://doi.org/10.83249/8dpw-q370).

A composite `n` with `φ(n) ∣ n - 1` would be odd, squarefree, and its prime factors would form an
independent set of primes (none divides another minus one). The paper proves that such an `n` has more
than `10^10` prime factors when `3 ∣ n`, and at least `24001` when `(n-1)/φ(n) ≥ 3`, with the same
bounds for `φ(n) ∣ n + 1`. For ideals of Dedekind domains it bounds the solutions uniformly and
classifies them completely in every positive characteristic. In the remaining case `n - 1 = 2φ(n)` a
solution has `k ≥ 16` prime factors and `10^48 < n < 2^(2^k)`. Bhattacharjee's K-deformed ladder writes a
solution as `k` steps `p/(p-1)` climbing to `2n/(n-1)`, with one window for every rung and every `k`, and
closes exactly at a solution; every solution lies in one of `82` windows, each closed below an explicit
number of prime factors. For sixteen prime factors, blocks `18`–`125` of the search are sealed, and the
twelve smallest primes form one of `238` explicit sets beginning with `5, 7, 13, 17, 19, 23, 37, 59`; the
programs, logs and certificates are in the paper's Supplementary Files. The files below check the exact
arithmetic used in the proofs.

## Closure map

![Closure map of the paper](closure-map/lehmer-closure-map.png)

The dependency graph of the paper: `222` results, `510` dependencies, `30` cited works and `31` closure
points. The trunk runs from Bhattacharjee's Lehmer covering theorem through the Cantor limit, the closure
theorem, Bhattacharjee's tube, the balance walk and Bhattacharjee's K-deformed ladder to the sealed blocks
and the main bounds, and down to the foundations. Every closure point assumes no named condition except the
Carmichael bound, which uses an announced asymptotic (cyan). The graph itself is in
[`closure-map/closure_map_graph.json`](closure-map/closure_map_graph.json).

| Lean theorem | Content |
|---|---|
| `six_primes_below_two`, `seven_primes_totient` | the six smallest primes from `5` on have `∏ p/(p-1) < 2`, so seven are needed and `φ(n) > 10^6` |
| `five_primes_mod3_below_three`, `seven_primes_mod3_totient` | the same for `3` and primes `≡ 2 (mod 3)` |
| `margin_quotient_three`, `margin_first_search`, `margin_companion` | the term `1/φ(n)` is absorbed by the margin `10^-6` of the searches |
| `den_mod_three`, `quotient_mod_three_lehmer`, `quotient_mod_three_companion`, `quotient_lower` | with `3 ∣ n`: `φ(n) ≡ 2 (mod 3)`, so `M ≥ 4` for `n - 1` and `M = 2` or `M ≥ 5` for `n + 1` |
| `two_thirds_of_four` | the product over the prime factors other than `3` exceeds `8/3` |
| `three_pow_mod_eight`, `eight_not_dvd_three_pow_add_one`, `companion_one_prime_three` | `2^k ∤ 3^k + 1` for `k ≥ 2`: no companion ideal above one odd prime |
| `char_two_companion_check` | companion multisets `{2^(t), 4^(c)}`: `3^c ∣ 2^(t+2c) + 1` iff `t` odd and `3^(c-1) ∣ t + 2c` (finite check) |
| `one_prime_lehmer_check` | `(p-1)^k ∣ p^k - 1` with `k ≥ 2` only for `p = 3`, `k ∈ {2, 4}` (finite check) |
| `doubling` | `A_1 ≤ T` and `A_{j+1} ≤ T A_j^2` give `A_j ≤ T^(2^j - 1)`: the uniform norm bound |
| `rho_lb_24000` … `rho_lb_24003`, `rho_i0_large` | integer lower bounds `w_i` with `(w_i - 1)^i < 2^(2^(i-23981))` for the size bound with `J = 24000` |
| `term_24000` … `term_24002`, `term_last` | `R_23981 < 3`: each term of the maximum, times `2.999999`, is below `3`, so `n < 2^(2^(k-23981))` when `(n-1)/φ(n) ≥ 3` |
| `nstar_value`, `nstar_totient`, `nstar_balance`, `nstar_above_two`, `stamp_odd` | the minimiser `n_* = 5·7·13·17·19·23·37·59·67·83·199 = 8165851206682715` has `φ(n_*) = 4082828417040384` and balance `n_* - 2φ(n_*) = 194372601947`, the stamp of the remaining case up to fourteen prime factors (odd, and positive: `n_*/φ(n_*) > 2`) |
| `nstar_primes`, `nstar_independent` | the eleven factors of `n_*` are prime and form an independent set |
| `nine_primes_room`, `nine_primes_value`, `ten_primes_below_two` | the products of `p/(p-1)` over the first nine and ten factors stay below `2` (`1.96602…`, `1.98999…`), and the first nine multiply to `494390700895` |
| `companion_thirty_five` | the companion balance `2φ(35) - 35 = 13` |

Build with `lake build`; `lake env lean Axioms.lean` prints the axioms of every theorem
(only `propext` and `Quot.sound`; several theorems use no axioms at all).

Toolchain: `leanprover/lean4:v4.36.0`, no dependencies.
