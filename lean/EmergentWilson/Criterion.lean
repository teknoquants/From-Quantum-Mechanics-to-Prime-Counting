-- EmergentWilson/Criterion.lean
import EmergentWilson.Lattice
import EmergentWilson.Zeta
import EmergentWilson.Vortex
import EmergentWilson.Spectrum

open Asymptotics Filter Real Topology

namespace EmergentWilson

noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑' (p : ℕ), if Nat.Prime p then
    ∑' (m : ℕ), if 1 ≤ m ∧ (p : ℝ) ^ m ≤ x then Real.log p else 0
  else 0

structure ConstructiveBouquetModel where
  G_N : ℕ → ℝ → ℝ
  G_inf : ℝ → ℝ
  expectedTrace : ℕ → ℕ → ℝ
  prime_isolation : ∀ (N : ℕ) (x : ℝ), 2 ≤ x →
    G_N N x = ∑ k ∈ Finset.range N,
      let p := Nat.nth Nat.Prime k
      ∑' (m : ℕ), if 1 ≤ m ∧ (p : ℝ) ^ m ≤ x
        then Real.log p * expectedTrace p m else 0  -- completed
  ramanujan_spectral_bound : ∃ C > 0, ∀ (N : ℕ) (x : ℝ), 2 ≤ x →
    |G_N N x - x| ≤ C * (x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2)
  inf_limit_tendsto : ∀ (x : ℝ), 2 ≤ x →
    Tendsto (fun N => G_N N x) atTop (𝓝 (G_inf x))
  vortex_convergence : ∃ C > 0, ∀ (x : ℝ), 2 ≤ x →
    |G_inf x - chebyshevPsi x| ≤ C * x ^ (1 / 2 : ℝ)

theorem prime_power_spectral_isolation (M : ConstructiveBouquetModel)
    (N : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    M.G_N N x = ∑ k ∈ Finset.range N,
      let p := Nat.nth Nat.Prime k
      ∑' (m : ℕ), if 1 ≤ m ∧ (p : ℝ) ^ m ≤ x
        then Real.log p * M.expectedTrace p m else 0 :=  -- completed
  M.prime_isolation N x hx

theorem uniform_ramanujan_pole_confinement (M : ConstructiveBouquetModel) :
    (fun x => M.G_inf x - x) =O[atTop]
      (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) := by
  obtain ⟨C, _, hC_bound⟩ := M.ramanujan_spectral_bound
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h_lim : Tendsto (fun N => |M.G_N N x - x|) atTop (𝓝 |M.G_inf x - x|) :=
    ((M.inf_limit_tendsto x hx).sub_const x).abs
  have h_le : |M.G_inf x - x| ≤ C * (x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) :=
    le_of_tendsto' h_lim (fun N => hC_bound N x hx)
  have h_nonneg : 0 ≤ x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg h_nonneg] using h_le

theorem infinite_volume_vortex_convergence (M : ConstructiveBouquetModel) :
    (fun x => M.G_inf x - chebyshevPsi x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, _, hC_bound⟩ := M.vortex_convergence
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h_nonneg : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg h_nonneg] using hC_bound x hx

theorem conditional_prime_power_error_bound (M : ConstructiveBouquetModel) :
    (fun x => chebyshevPsi x - x) =O[atTop]
      (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) := by  -- completed
  have h1 : (fun x => chebyshevPsi x - M.G_inf x) =O[atTop]
      (fun x => x ^ (1 / 2 : ℝ)) :=  -- completed
    (infinite_volume_vortex_convergence M).neg_left.congr'
      (by filter_upwards with x; ring) EventuallyEq.rfl
  have h1' := h1.trans Spectrum.sqrt_isBigO_sqrt_mul_log_sq
  have h2 := uniform_ramanujan_pole_confinement M
  refine (h1'.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with x; ring

end EmergentWilson
