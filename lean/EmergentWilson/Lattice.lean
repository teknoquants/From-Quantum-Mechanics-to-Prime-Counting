-- EmergentWilson/Lattice.lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace EmergentWilson.Lattice

structure Complex2D (V E P : Type*) [Fintype V] [Fintype E] [Fintype P] where
  bareCoupling : ℝ
  coupling_pos : 0 < bareCoupling

theorem oriented_edge_card {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    (_Λ : Complex2D V E P) : Fintype.card (E ⊕ E) = 2 * Fintype.card E := by
  simp [Fintype.card_sum, two_mul]

theorem primitive_period_divides (n k : ℕ) (hdiv : k ∣ n) : ∃ m : ℕ, n = k * m :=
  hdiv  -- completed

theorem normalized_wilson_trace_abs_le_one (m : ℕ) (φ : ℝ) :
    |Real.cos ((m : ℝ) * φ)| ≤ 1 := Real.abs_cos_le_one ((m : ℝ) * φ)

theorem double_cover_lift_sign_sq (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem partition_function_bounds (β : ℝ) (numPlaquettes : ℕ) (Φ : ℝ)
    (hβ : 0 < β) (hΦ_lower : -(numPlaquettes : ℝ) ≤ Φ)
    (hΦ_upper : Φ ≤ (numPlaquettes : ℝ)) :  -- completed
    Real.exp (-β * (numPlaquettes : ℝ)) ≤ Real.exp (β * Φ) ∧
    Real.exp (β * Φ) ≤ Real.exp (β * (numPlaquettes : ℝ)) := by
  constructor
  · apply Real.exp_le_exp.mpr; nlinarith
  · apply Real.exp_le_exp.mpr; nlinarith

end EmergentWilson.Lattice
