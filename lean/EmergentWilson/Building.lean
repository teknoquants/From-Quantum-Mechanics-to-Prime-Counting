-- EmergentWilson/Building.lean
-- Two-prime building Λ₂ = 𝒯₂ × 𝒯₃ and the multi-prime commutator modes (Section 7)
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Asymptotics
import EmergentWilson.Spectrum

open Asymptotics Filter Real

namespace EmergentWilson.Building

/-- Area of the (m, n) commutator surface: A(m, n) = (m log 2)(n log 3). -/
noncomputable def commutatorArea (m n : ℕ) : ℝ :=
  ((m : ℝ) * Real.log 2) * ((n : ℝ) * Real.log 3)

theorem commutatorArea_nonneg (m n : ℕ) : 0 ≤ commutatorArea m n := by
  unfold commutatorArea
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  positivity

/-- Peierls-type area-law weight: exp(−σ A(m, n)) ≤ 1 for σ ≥ 0. -/
theorem peierlsContourBound (σ : ℝ) (hσ : 0 ≤ σ) (m n : ℕ) :
    Real.exp (-σ * commutatorArea m n) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hA := commutatorArea_nonneg m n
  nlinarith

/-- Concrete threshold: σ ≥ 1/(2 log 3) gives σ n log 3 ≥ 1/2 for every n ≥ 1. -/
theorem tension_threshold (σ : ℝ) (hσ : 1 / (2 * Real.log 3) ≤ σ)
    (n : ℕ) (hn : 1 ≤ n) : 1 / 2 ≤ σ * n * Real.log 3 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ' : 1 ≤ σ * (2 * Real.log 3) := (div_le_iff₀ (by positivity)).mp hσ
  have key : 1 / 2 ≤ σ * Real.log 3 := by linarith
  have hp : 0 ≤ σ * Real.log 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hp]

/-- Damping factor of a two-prime mode: exp(−σ log p log q) = p^(−σ log q). -/
theorem damping_eq_rpow (σ p q : ℝ) (hp : 0 < p) :
    Real.exp (-σ * Real.log p * Real.log q) = p ^ (-σ * Real.log q) := by
  rw [Real.rpow_def_of_pos hp]
  congr 1
  ring

/-- For q ≥ 3 the damping is at least as strong as at q = 3. -/
theorem damping_le_three (σ p q : ℝ) (hσ : 0 ≤ σ) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    p ^ (-σ * Real.log q) ≤ p ^ (-σ * Real.log 3) := by
  apply Real.rpow_le_rpow_of_exponent_le hp
  have h : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) hq
  nlinarith

/-- Finite-volume deficit: if G ≤ N log x then |G − x| ≥ x − N log x.
    No bound O(x^(1/2) log² x) on Ḡ_N(x) − x can hold uniformly in N. -/
theorem finite_volume_deficit (G x N : ℝ) (hG : G ≤ N * Real.log x) :
    x - N * Real.log x ≤ |G - x| := by
  calc x - N * Real.log x ≤ x - G := by linarith
    _ ≤ |x - G| := le_abs_self _
    _ = |G - x| := abs_sub_comm _ _

/-- Theorem 5A (frontier equivalence). If Ḡ∞ − ψ = O(x^(1/2)), then
    Ḡ∞ − x = O(x^(1/2) log² x) holds if and only if ψ − x = O(x^(1/2) log² x).
    By von Koch's theorem the right-hand side is the Riemann hypothesis. -/
theorem frontier_equivalence_iff_rh (G ψ : ℝ → ℝ)
    (h3 : (fun x => G x - ψ x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ))) :
    ((fun x => G x - x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2)) ↔
    ((fun x => ψ x - x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2)) := by
  have h3' := h3.trans Spectrum.sqrt_isBigO_sqrt_mul_log_sq
  constructor
  · intro h
    exact (h.sub h3').congr' (by filter_upwards with x; ring) EventuallyEq.rfl
  · intro h
    exact (h.add h3').congr' (by filter_upwards with x; ring) EventuallyEq.rfl

/-- Theorem 6. Given the Riemann hypothesis in von Koch form (announced proof, [11])
and the Lemma 3 comparison, the Wilson-loop prime count has square-root error. -/
theorem wilson_prime_count_of_rh (G ψ : ℝ → ℝ)
    (h3 : (fun x => G x - ψ x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ)))
    (hRH : (fun x => ψ x - x) =O[atTop]
      (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2)) :
    (fun x => G x - x) =O[atTop] (fun x => x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) :=
  (frontier_equivalence_iff_rh G ψ h3).mpr hRH

end EmergentWilson.Building
