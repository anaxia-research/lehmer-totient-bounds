/-!
# Size bound for quotient at least three (search up to 24000 primes)

For `s = 23981` and `J = 24000`, put `θ_i = 2^(2^(i-s))` and let `w_i` be the
integers below. The first group of theorems shows `(w_i - 1)^i < θ_i`, so `w_i`
is at most the least integer `x` with `x^i ≥ θ_i`. The second group is the
exact rational arithmetic showing `R_s < 3`, where `V* = 2.999999`:
each term of the maximum defining `R_s`, multiplied by `V*`, is below `3`.
-/

namespace LehmerTotientBounds.SizeBound

set_option exponentiation.threshold 10000000


/-- `w_{24000} = 3767910` lies below the root of `θ_{24000}`. -/
theorem rho_lb_24000 : (3767910 - 1 : Nat) ^ 24000 < 2 ^ (2 ^ 19) := by decide

/-- `w_{24001} = 14179248428758` lies below the root of `θ_{24001}`. -/
theorem rho_lb_24001 : (14179248428758 - 1 : Nat) ^ 24001 < 2 ^ (2 ^ 20) := by decide

/-- `w_{24002} = 200544401992897559963241399` lies below the root of `θ_{24002}`. -/
theorem rho_lb_24002 : (200544401992897559963241399 - 1 : Nat) ^ 24002 < 2 ^ (2 ^ 21) := by decide

/-- `w_{24003} = 40015616313020771509581217318199110066806682482528227` lies below the root of `θ_{24003}`. -/
theorem rho_lb_24003 : (40015616313020771509581217318199110066806682482528227 - 1 : Nat) ^ 24003 < 2 ^ (2 ^ 22) := by decide

/-- `w_{24003} > 10^30`, as required of the index `i₀ = 24003`. -/
theorem rho_i0_large : (40015616313020771509581217318199110066806682482528227 : Nat) > 10 ^ 30 := by decide

/-- Term `i = 24000`: `V* (w_i+2)/(w_i+1) ∏ w_l/(w_l-1) < 3`. -/
theorem term_24000 : 2999999 * (3767910 + 2) * (1) < 3000000 * (3767910 + 1) * (1) := by decide

/-- Term `i = 24001`: `V* (w_i+2)/(w_i+1) ∏ w_l/(w_l-1) < 3`. -/
theorem term_24001 : 2999999 * (14179248428758 + 2) * (14179248428758) < 3000000 * (14179248428758 + 1) * ((14179248428758 - 1)) := by decide

/-- Term `i = 24002`: `V* (w_i+2)/(w_i+1) ∏ w_l/(w_l-1) < 3`. -/
theorem term_24002 : 2999999 * (200544401992897559963241399 + 2) * (14179248428758*200544401992897559963241399) < 3000000 * (200544401992897559963241399 + 1) * ((14179248428758 - 1)*(200544401992897559963241399 - 1)) := by decide

/-- Last term: `V* (1 + 16/(w_{i₀}-2)) ∏ w_l/(w_l-1) < 3`. -/
theorem term_last : 2999999 * (40015616313020771509581217318199110066806682482528227 + 14) * (14179248428758*200544401992897559963241399) < 3000000 * (40015616313020771509581217318199110066806682482528227 - 2) * ((14179248428758 - 1)*(200544401992897559963241399 - 1)) := by decide

end LehmerTotientBounds.SizeBound
