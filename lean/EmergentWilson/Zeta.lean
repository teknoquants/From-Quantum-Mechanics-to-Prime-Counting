-- EmergentWilson/Zeta.lean
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EmergentWilson.Zeta

noncomputable def geodesicNorm (len : ℝ) : ℝ := Real.exp len

theorem cutoff_iff_log_le (len x : ℝ) (hx : 0 < x) :
    geodesicNorm len ≤ x ↔ len ≤ Real.log x := by
  unfold geodesicNorm
  exact Real.exp_le_iff_le_log hx

theorem prime_cycle_power_norm (p m : ℕ) (hp : 0 < p) :
    geodesicNorm ((m : ℝ) * Real.log p) = (p : ℝ) ^ m := by
  unfold geodesicNorm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [mul_comm, Real.exp_mul, Real.exp_log hp_pos, Real.rpow_natCast]

theorem ramanujan_pole_confinement (q absLambda reS : ℝ)
    (hq : 1 < q) (hλ_pos : 0 < absLambda) (h_ram : absLambda ≤ Real.sqrt q)
    (h_pole : reS = Real.log absLambda / Real.log q) : reS ≤ 1 / 2 := by
  have hq_pos : 0 < q := by linarith
  have hlog_q_pos : 0 < Real.log q := Real.log_pos hq
  have hlog_le : Real.log absLambda ≤ Real.log (Real.sqrt q) :=
    Real.log_le_log hλ_pos h_ram  -- completed
  rw [Real.log_sqrt hq_pos.le] at hlog_le
  rw [h_pole, div_le_iff₀ hlog_q_pos]
  linarith

end EmergentWilson.Zeta
