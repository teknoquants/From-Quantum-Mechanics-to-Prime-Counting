-- EmergentWilson/Vortex.lean
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace EmergentWilson.Vortex

noncomputable def expectedCenterSign (δ : ℝ) (m : ℕ) : ℝ :=
  (1 - δ) * (1 : ℝ) ^ m + δ * (-1 : ℝ) ^ m

theorem expected_center_sign_even (δ : ℝ) (k : ℕ) :
    expectedCenterSign δ (2 * k) = 1 := by
  unfold expectedCenterSign
  simp [pow_mul]

theorem expected_center_sign_odd (δ : ℝ) (k : ℕ) :
    expectedCenterSign δ (2 * k + 1) = 1 - 2 * δ := by
  unfold expectedCenterSign
  simp [pow_add, pow_mul]
  ring

theorem summable_vortex_majorant :
    Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 4) := by
  have h_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ))) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h_rpow
  · by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlog_le : Real.log n ≤ (n : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)  -- completed
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast,
        div_le_iff₀ (by positivity)]  -- completed
      calc Real.log n ≤ (n : ℝ) := hlog_le
        _ = ((n : ℝ) ^ 3)⁻¹ * (n : ℝ) ^ 4 := by field_simp; ring  -- completed

end EmergentWilson.Vortex
