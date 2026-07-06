import Mathlib

/-
How to use Lean
-/

def seq_conv_to (a: ℕ -> ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

theorem squeeze_thm (a b c : ℕ -> ℝ) (L : ℝ)
  (a_le_b : a <= b) (b_le_c : b <= c)
  (a_to_L : seq_conv_to a L) (c_to_L :seq_conv_to c L) :
  seq_conv_to b L := by
  unfold seq_conv_to
  unfold seq_conv_to at a_to_L
  unfold seq_conv_to at c_to_L
  intro ε ε_pos
  obtain ⟨N1, hN1⟩ := a_to_L ε ε_pos
  obtain ⟨N2, hN2⟩ := c_to_L ε ε_pos
  let N : ℕ := max N1 N2
  use N
  have N1_le_N : N1 ≤ N := by exact le_max_left N1 N2
  have N2_le_N : N2 ≤ N := by exact le_max_right N1 N2
  intro n n_ge_N
  have n_ge_N1 : n ≥ N1 := by linarith[n_ge_N, N1_le_N ]
  have n_ge_N2 : n ≥ N2 := by linarith[n_ge_N, N2_le_N ]
  rw[abs_lt]
  specialize hN1 n n_ge_N1
  specialize hN2 n n_ge_N2
  rw[abs_lt] at hN1
  rw[abs_lt] at hN2
  have lower_ineq : -ε < b n - L := by linarith[hN1.left, a_le_b n]
  have upper_ineq : b n - L < ε := by linarith[hN2.right, b_le_c n]
  exact ⟨lower_ineq, upper_ineq⟩
