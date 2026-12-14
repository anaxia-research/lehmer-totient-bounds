# lehmer-totient-bounds

Lean 4 formalization accompanying the paper
*Lehmer's Totient Problem for Integers and Ideals* by Deep Bhattacharjee, Ushashi Bhattacharya and Catherine Demetriades.

A composite `n` with `φ(n) ∣ n - 1` would be odd, squarefree, and its prime factors would form an
independent set of primes (none divides another minus one). The paper proves that such an `n` has more
than `10^10` prime factors when `3 ∣ n`, and at least `24001` when `(n-1)/φ(n) ≥ 3`, with the same
bounds for `φ(n) ∣ n + 1`, and it treats the analogous problem for ideals of Dedekind domains.
The files below check the exact arithmetic used in those proofs.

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

Build with `lake build`; `lake env lean Axioms.lean` prints the axioms of every theorem
(only `propext` and `Quot.sound`; several theorems use no axioms at all).

Toolchain: `leanprover/lean4:v4.36.0`, no dependencies.
