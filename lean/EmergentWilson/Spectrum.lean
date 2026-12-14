-- EmergentWilson/Spectrum.lean
import Mathlib.Analysis.Asymptotics.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Asymptotics Filter Real

namespace EmergentWilson.Spectrum

theorem ramanujan_bound_sq_iff (q absLambda : ℝ) (hq : 0 ≤ q)
    (hλ : 0 ≤ absLambda) :  -- completed
    absLambda ≤ Real.sqrt q ↔ absLambda ^ 2 ≤ q := by
  constructor
  · intro h
    calc absLambda ^ 2 ≤ (Real.sqrt q) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hλ,
            abs_of_nonneg (Real.sqrt_nonneg q)])  -- completed
      _ = q := Real.sq_sqrt hq
  · intro h
    calc absLambda = Real.sqrt (absLambda ^ 2) := (Real.sqrt_sq hλ).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt h

lemma sqrt_isBigO_sqrt_mul_log_sq :
    (fun x : ℝ => x ^ (1 / 2 : ℝ)) =O[atTop]
      (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) := by  -- completed
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlog_sq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  have hsqrt_nonneg : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg,
    abs_of_nonneg (mul_nonneg hsqrt_nonneg (by positivity))]
  nlinarith

end EmergentWilson.Spectrum
