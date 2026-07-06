/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Kevin Buzzard
-/
import Mathlib.Tactic -- imports all the Lean tactics
import FormalisingMathematics2026.Solutions.Section02reals.Sheet5
import Mathlib.Data.Real.Sign
import Mathlib.Data.Sign.Basic
import Mathlib

-- import a bunch of previous stuff
set_option linter.unusedVariables false

namespace Section2sheet6

open Section2sheet3solutions Section2sheet5solutions

/-

# Harder questions

Here are some harder questions. Don't feel like you have
to do them. We've seen enough techniques to be able to do
all of these, but the truth is that we've seen a ton of stuff
in this course already, so probably you're not on top of all of
it yet, and furthermore we have not seen
some techniques which will enable you to cut corners. If you
want to become a real Lean expert then see how many of these
you can do. I will go through them all in class,
so if you like you can try some of them and then watch me
solving them.

Good luck!
-/
/-- If `a(n)` tends to `t` then `37 * a(n)` tends to `37 * t`-/
theorem tendsTo_thirtyseven_mul (a : ℕ → ℝ) (t : ℝ) (h : TendsTo a t) :
    TendsTo (fun n ↦ 37 * a n) (37 * t) := by
  change ∀ ε1 > 0, ∃ B : ℕ, ∀ n, B ≤ n → |a n - t| < ε1 at h
  intro ε hε
  norm_num
  have hε' : ε / 37 > 0 := by norm_num [hε]
  specialize h (ε / 37) hε'
  choose B hB using h
  field_simp at hB
  use B
  intro n hn
  specialize hB n hn
  have h_calc: |37 * a n - 37 * t| = |a n - t| * 37 := by
    rewrite [<-mul_sub 37 (a n) t, abs_mul 37 (a n - t)]
    ring
  rewrite[h_calc]
  exact hB












/-- If `a(n)` tends to `t` and `c` is a positive constant then
`c * a(n)` tends to `c * t`. -/
theorem tendsTo_pos_const_mul {a : ℕ → ℝ} {t : ℝ} (h : TendsTo a t) {c : ℝ} (hc : 0 < c) :
    TendsTo (fun n ↦ c * a n) (c * t) := by
  change ∀ ε1 > 0, ∃ B : ℕ, ∀ n, B ≤ n → |a n - t| < ε1 at h
  intro ε hε
  norm_num
  have hε' : ε / c > 0 := by exact div_pos hε hc
  specialize h (ε / c) hε'
  choose B hB using h
  field_simp at hB
  use B
  intro n hn
  specialize hB n hn
  have h_calc: |c * a n - c * t| = c * |a n - t| := by
    calc
      |c * a n - c * t| = |c * (a n - t)| := by ring_nf
      _ = |c| * |a n - t| := by exact abs_mul c (a n - t)
      _ = c * |a n - t| := by rw [abs_of_pos hc]
  rewrite[h_calc, mul_comm]
  exact hB

/-- If `a(n)` tends to `t` and `c` is a constant then `c * a(n)` tends
to `c * t`. -/
theorem tendsTo_const_mul {a : ℕ → ℝ} {t : ℝ} (c : ℝ) (h : TendsTo a t) :
    TendsTo (fun n ↦ c * a n) (c * t) := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have h_neg : TendsTo (fun n ↦ -a n) (-t) := by simpa using tendsTo_neg h
    have h_pos : TendsTo (fun n ↦ (-c) * (-a n)) ((-c) * -t) :=
      tendsTo_pos_const_mul h_neg (neg_pos.mpr hc)
    simpa [neg_mul, mul_neg] using h_pos
  · rewrite[hc]
    intro ε hε
    use 1
    intro n hn
    norm_num
    exact hε
  · exact tendsTo_pos_const_mul h hc



/-- If `a(n)` tends to `t` and `c` is a constant then `a(n) * c` tends
to `t * c`. -/
theorem tendsTo_mul_const {a : ℕ → ℝ} {t : ℝ} (c : ℝ) (h : TendsTo a t) :
    TendsTo (fun n ↦ a n * c) (t * c) := by
  simp [mul_comm]
  rewrite [mul_comm]
  apply tendsTo_const_mul c h



-- another proof of this result
theorem tendsTo_neg' {a : ℕ → ℝ} {t : ℝ} (ha : TendsTo a t) : TendsTo (fun n ↦ -a n) (-t) := by
  simpa using tendsTo_const_mul (-1) ha

/-- If `a(n)-b(n)` tends to `t` and `b(n)` tends to `u` then
`a(n)` tends to `t + u`. -/
theorem tendsTo_of_tendsTo_sub {a b : ℕ → ℝ} {t u : ℝ} (h1 : TendsTo (fun n ↦ a n - b n) t)
    (h2 : TendsTo b u) : TendsTo a (t + u) := by
  simpa using tendsTo_add h1 h2

/-- If `a(n)` tends to `t` then `a(n)-t` tends to `0`. -/
theorem tendsTo_sub_lim_iff {a : ℕ → ℝ} {t : ℝ} : TendsTo a t ↔ TendsTo (fun n ↦ a n - t) 0 := by
  have ht : TendsTo (fun n ↦ t) t := by simpa using tendsTo_const t
  constructor
  · intro ha
    have h_neg_t : TendsTo (fun n ↦ (-t)) (-t) := by simpa using tendsTo_neg' ht
    simpa using tendsTo_add ha h_neg_t
  · intro h_a_sub_t
    simpa using tendsTo_of_tendsTo_sub h_a_sub_t ht

/-- If `a(n)` and `b(n)` both tend to zero, then their product tends
to zero. -/
theorem tendsTo_zero_mul_tendsTo_zero {a b : ℕ → ℝ} (ha : TendsTo a 0) (hb : TendsTo b 0) :
    TendsTo (fun n ↦ a n * b n) 0 := by
  intro ε hε
  norm_num
  change ∀ ε1 > 0, ∃ B1 : ℕ, ∀ n, B1 ≤ n → |a n - 0| < ε1 at ha
  change ∀ ε2 > 0, ∃ B2 : ℕ, ∀ n, B2 ≤ n → |b n - 0| < ε2 at hb
  norm_num at ha hb
  have hε' : √ε > 0 := by positivity
  specialize ha √ε hε'
  specialize hb √ε hε'
  choose B1 hB1 using ha
  choose B2 hB2 using hb
  use max B1 B2
  intro n hn
  have ⟨hn1, hn2⟩ := max_le_iff.mp hn
  specialize hB1 n hn1
  specialize hB2 n hn2
  have h_calc: |a n| * |b n| <  √ε * √ε := by
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hB1) hB2 (by positivity) hε'
--an AI assistant proposed mul_lt_mul with an added |b n| > 0 hypothesis not implied by the goal;
--corrected using mul_lt_mul_of_le_of_lt_of_nonneg_of_pos,
-- which matches the actual available bounds

  rewrite[Real.mul_self_sqrt (le_of_lt hε)] at h_calc
  exact h_calc



/-- If `a(n)` tends to `t` and `b(n)` tends to `u` then
`a(n)*b(n)` tends to `t*u`. -/
theorem tendsTo_mul (a b : ℕ → ℝ) (t u : ℝ) (ha : TendsTo a t) (hb : TendsTo b u) :
    TendsTo (fun n ↦ a n * b n) (t * u) := by
-- (a - t) tends to 0, (b-u) tends to 0 -- apply tendsTo_sub_lim_iff
  have hat : TendsTo (fun n ↦ a n - t) 0 := by simpa using tendsTo_sub_lim_iff.mp ha
  have hbu : TendsTo (fun n ↦ b n - u) 0 := by simpa using tendsTo_sub_lim_iff.mp hb
-- (a-t)*(b-u) tends to 0 -- apply tendsTo_zero_mul_tendsTo_zero
  have hatbu : TendsTo (fun n ↦ (a n - t) * (b n - u)) 0 := by
    simpa using tendsTo_zero_mul_tendsTo_zero hat hbu
--a* b - ( u* a + t * b) + t* u tends to 0 -- funext
  have hatbu' : TendsTo (fun n ↦ a n * b n + (- t) * b n + a n * (- u) + (-t) * (-u)) 0 := by
    have heq : (fun n ↦ a n * b n + (- t) * b n + a n * (- u) + (-t) * (-u))
         = (fun n ↦ (a n - t) * (b n - u)) := by
      funext n
      ring
    rw [heq]
    exact hatbu
-- u * a tends to u * t , t * b tends to t * u
  have ha1 : TendsTo (fun n ↦ a n * u) (t * u) := by simpa using tendsTo_mul_const u ha
  have hb1 : TendsTo (fun n ↦ t * b n) (t * u) := by simpa using tendsTo_const_mul t hb
-- t * u tendsTo_const
  have htu1 : TendsTo (fun n ↦ t * u) (t * u) := by simpa using tendsTo_const (t * u)
  have ha1b1 : TendsTo (fun n ↦ a n * u + t * b n) (t * u + t * u) :=
    tendsTo_add ha1 hb1
  have hr' : TendsTo (fun n ↦ a n * u + t * b n - t * u) (t * u + t * u - t * u) :=
    tendsTo_sub ha1b1 htu1
  have hr : TendsTo (fun n ↦ a n * u + t * b n - t * u) (t * u) := by
    have hval : t * u + t * u - t * u = t * u := by ring
    rwa [hval] at hr'
-- add hatbu' and hr: the a * u, t * b, t * u terms cancel, leaving a * b, with limit 0 + t*u
  have hfinal := tendsTo_add hatbu' hr
  have heq2 : (fun n ↦ (a n * b n + (- t) * b n + a n * (- u) + (-t) * (-u))
                       + (a n * u + t * b n - t * u))
            = (fun n ↦ a n * b n) := by
    funext n
    ring
  rw [heq2] at hfinal
  norm_num at hfinal
  exact hfinal



-- something we never used!
/-- A sequence has at most one limit. -/
theorem tendsTo_unique (a : ℕ → ℝ) (s t : ℝ) (hs : TendsTo a s) (ht : TendsTo a t) : s = t := by
  change ∀ ε > 0, ∃ B : ℕ, ∀ n, B ≤ n → |a n - s| < ε at hs
  change ∀ ε > 0, ∃ B : ℕ, ∀ n, B ≤ n → |a n - t| < ε at ht
  by_contra hne
  have hst : |s - t| > 0 := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := |s - t| / 2 with hε_def
  have hε : ε > 0 := by positivity
  obtain ⟨B1, hB1⟩ := hs ε hε
  obtain ⟨B2, hB2⟩ := ht ε hε
  set B := max B1 B2 with hB_def
  have hn1 : B1 ≤ B := le_max_left B1 B2
  have hn2 : B2 ≤ B := le_max_right B1 B2
  have h1 : |a B - s| < ε := hB1 B hn1
  have h2 : |a B - t| < ε := hB2 B hn2
  have h_contra : |s - t| < |s - t| := by
    calc
      |s - t| = |(s - a B) + (a B - t)| := by rw [show s - t = (s - a B) + (a B - t) from by ring]
      _ ≤ |s - a B| + |a B - t| := abs_add_le (s - a B) (a B - t)
      _ = |a B - s| + |a B - t| := by rw [abs_sub_comm s (a B)]
      _ < ε + ε := by linarith [h1, h2]
      _ = 2 * ε := by ring
      _ = |s - t| := by rw [hε_def]; ring
  linarith [h_contra]




end Section2sheet6
