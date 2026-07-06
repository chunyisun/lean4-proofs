import Mathlib

set_option linter.unusedSimpArgs false

/-
Kevin Buzzard's 2024 Formalising Mathematics notes remarked that no direct proof of
0.54 < Real.cos 1 < 0.55
existed in Mathlib at the time. I closed that gap by deriving and formalizing
a degree-4 Taylor bound (cos_bound_4), extending Mathlib's existing degree-2 cos_bound.
-/

namespace Complex
variable (x y : ℂ)

open BigOperators
open Finset

theorem cos_bound_4 {x : ℂ} (hx : ‖x‖ ≤ 1) :
  ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ ≤ ‖x‖ ^ 6 * (7 / 4320) :=
  calc
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ =
        ‖(exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial) / 2 +
         (exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial) / 2‖ := by
      simp [cos, field, Finset.sum_range_succ, Nat.factorial]
      grind [I_sq, two_ne_zero]
    _ ≤ ‖exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial‖ / 2 +
        ‖exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial‖ / 2 := by
      grw [norm_add_le]
      simp
    _ ≤ ‖-x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [exp_bound (by simpa) (by simp), exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 6 * (7 / 4320) := by norm_num



lemma cos_series_odd_cancel (x : ℂ) (m : ℕ) :
    ((-x * I) ^ (2 * m + 1) / (2 * m + 1).factorial
      + (x * I) ^ (2 * m + 1) / (2 * m + 1).factorial) / 2 = 0 := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hsum : (-x * I) + (x * I) = 0 := by ring
  have hzero : (-x * I) ^ (2 * m + 1) + (x * I) ^ (2 * m + 1) = 0 :=
    hodd.pow_add_pow_eq_zero hsum
  have hcombine :
      ((-x * I) ^ (2 * m + 1) / (2 * m + 1).factorial
        + (x * I) ^ (2 * m + 1) / (2 * m + 1).factorial) / 2
      = ((-x * I) ^ (2 * m + 1) + (x * I) ^ (2 * m + 1)) / (2 * (2 * m + 1).factorial) := by
    ring
  rw [hcombine, hzero, zero_div]


lemma cos_series_even (x : ℂ) (m : ℕ) :
    ((-x * I) ^ (2 * m) / (2 * m).factorial
      + (x * I) ^ (2 * m) / (2 * m).factorial) / 2
      = (-1) ^ m * x ^ (2*m) / (2 * m).factorial := by
  rw[mul_pow, mul_pow, pow_mul I, Complex.I_sq, pow_mul (-x), neg_sq]
  ring_nf


lemma cos_bound_partial_sum (x : ℂ) (k : ℕ) :
  ∑ l ∈ range (2 * k + 2), ((-x * I) ^ l / l.factorial + (x * I) ^ l / l.factorial) / 2
  = ∑ m ∈ range (k + 1), (-1) ^ m * x ^ (2 * m) / (2 * m).factorial := by
  induction k with
  | zero =>
    simp
    rw[sum_range_succ]
    simp
  | succ k ih =>
    nth_rewrite 2 [sum_range_succ]
    have h2k_calc : 2 * (k + 1) = 2 * k + 1 + 1 := by ring_nf
    have h2k_calc' : 2 * k + 1 + 1 = 2 * k + 2 := by norm_num
    rw[sum_range_succ, h2k_calc, sum_range_succ, h2k_calc']
    have hodd := cos_series_odd_cancel x (k + 1)
    have heven :=  cos_series_even x (k + 1)
    rw[h2k_calc, h2k_calc'] at *
    rw[ih, heven, hodd]
    ring_nf


#check Complex.exp_bound


theorem cos_bound_2k {x : ℂ} {k : ℕ} (hx : ‖x‖ ≤ 1) :
  ‖cos x - ∑ m ∈ range (k + 1), (-1) ^ m * x ^ (2 * m) / (2 * m).factorial‖
    ≤ ‖x‖ ^ (2 * k + 2) * ((2 * k + 3) * ((2 * k + 2).factorial * (2 * k + 2 : ℕ) : ℝ)⁻¹) := by
  have h_cos_part : ∑ m ∈ range (k + 1), (-1) ^ m * x ^ (2 * m) / (2 * m).factorial
    = ∑ l ∈ range (2 * k + 2), ((-x * I) ^ l / l.factorial + (x * I) ^ l / l.factorial) / 2 := by
    rw[<-cos_bound_partial_sum]
  have h_cos_def : cos x = (exp (-x * I) + exp (x * I)) / 2 := by rw[cos, add_comm]
  have hS : ∑ l ∈ range (2 * k + 2), ((-x * I) ^ l / l.factorial + (x * I) ^ l / l.factorial) / 2
      = (∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial
          + ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h_lhs : cos x - ∑ m ∈ range (k + 1), (-1) ^ m * x ^ (2 * m) / (2 * m).factorial
               = (exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial) / 2
                 + (exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial) / 2 := by
    grw[h_cos_def, h_cos_part]
    rw [hS]
    ring
  have h_norm_add : ‖(exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial) / 2
                     + (exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial) / 2‖
                     ≤ ‖(exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial) / 2‖
                     + ‖(exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial) / 2‖ := by grw[norm_add_le]
  have hk : 2 * k + 2 > 0 := by norm_num
  have hxi : ‖x * I‖ = ‖x‖ := by rw[norm_mul, norm_I, mul_one]
  have hxi' : ‖-x * I‖ = ‖x‖ := by rw[norm_mul,norm_neg, norm_I, mul_one]
  have hz : ‖x * I‖ ≤ 1 := by rw[hxi]; exact hx
  have hz' : ‖-x * I‖ ≤ 1 := by rw[hxi']; exact hx
  have hb1 : ‖exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial‖ ≤
               ‖x‖ ^ (2 * k + 2) * ((2 * k + 2).succ * ((2 * k + 2).factorial * (2 * k + 2 : ℕ ) : ℝ )⁻¹) := by
    grw[exp_bound hz hk, hxi]
  have hb2 : ‖exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial‖ ≤
               ‖x‖ ^ (2 * k + 2) * ((2 * k + 2).succ * ((2 * k + 2).factorial * (2 * k + 2 : ℕ ) : ℝ )⁻¹) := by
    grw[exp_bound hz' hk, hxi']
  rw [h_lhs]
  refine h_norm_add.trans ?_
  have e1 : ‖(exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial) / 2‖
      = ‖exp (-x * I) - ∑ l ∈ range (2 * k + 2), (-x * I) ^ l / l.factorial‖ / 2 := by
    rw [norm_div]; norm_num
  have e2 : ‖(exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial) / 2‖
      = ‖exp (x * I) - ∑ l ∈ range (2 * k + 2), (x * I) ^ l / l.factorial‖ / 2 := by
    rw [norm_div]; norm_num
  rw [e1, e2]
  have hfinal : ‖x‖ ^ (2 * k + 2) * ((2 * k + 2).succ * ((2 * k + 2).factorial * (2 * k + 2 : ℕ) : ℝ)⁻¹) / 2
      + ‖x‖ ^ (2 * k + 2) * ((2 * k + 2).succ * ((2 * k + 2).factorial * (2 * k + 2 : ℕ) : ℝ)⁻¹) / 2
      = ‖x‖ ^ (2 * k + 2) * ((2 * k + 3) * ((2 * k + 2).factorial * (2 * k + 2 : ℕ) : ℝ)⁻¹) := by
    have hsucc : ((2 * k + 2).succ : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
    rw [hsucc]; ring
  linarith [hb1, hb2, hfinal]












end Complex

namespace Real

open Complex

theorem cos_bound_4 {x : ℝ} (hx : |x| ≤ 1) : |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 * (7 / 4320) := by
  simpa [← ofReal_cos, ← norm_eq_abs, ← norm_real] using Complex.cos_bound_4 (x := x) (by simpa)

end Real

example : 0.54 < Real.cos 1 ∧ Real.cos 1 < 0.55 := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have f : |Real.cos 1 - (1 - 1 ^ 2 / 2 + 1 ^ 4 / 24)| ≤ |1| ^ 6 * (7 / 4320) := by
    simpa using (Real.cos_bound_4 h1)
  rw [abs_le] at f          -- f : -(|1|^6*(7/4320)) ≤ cos 1 - P  ∧  cos 1 - P ≤ |1|^6*(7/4320)
  constructor
  · -- lower bound
    have hnum : (0.54 : ℝ) < (1 - 1 ^ 2 / 2 + 1 ^ 4 / 24) - |1| ^ 6 * (7 / 4320) := by norm_num
    linarith [f.1]
  · -- upper bound
    have hnum : (1 - 1 ^ 2 / 2 + 1 ^ 4 / 24) + |1| ^ 6 * (7 / 4320) < (0.55 : ℝ) := by norm_num
    linarith [f.2]
