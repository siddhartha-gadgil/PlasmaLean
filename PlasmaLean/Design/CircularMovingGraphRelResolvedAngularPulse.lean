/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularEnd

/-! # A first-order phase estimate for each sufficiently fine pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

variable {r : Preparation} {c e R₀ C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} {F : Phase → ℝ}
  (l : SpatialLaunch x e R₀ C K Ω W)
  {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
  (v : TestProfile F) {ε s : ℝ} (j : 0 < ε)


include l hp v j

theorem approximate
    {K L η t : ℝ} {a : Source (charges e) T ρ M N P G}
    {g : ∀ i : Fin 6, Measurable (fun r : ℝ => α i/r^3)}
    (r : Pulse a g masses masses_pos κ p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (k : Cost G (charges e) T ρ M N P L K) (pk : 0 ≤ K)
    (a₀ : MemLp (⇑x₀) 2 ν) (h₀ : Truncated L x₀)
    (b₀ : ⇑x₀ =ᵐ[ν] launch x e W)
    (h₁ : ∀ s ∈ Ioo (0:ℝ) t, Truncated L (f s)) {C₀ : Phase → ℝ} {I : Space → Space}
    (eq : ∀ s, collision a s x₀ =ᵐ[ν] C₀)
    (hη : 0 < η) (t₁ : t ∈ Ioc (0:ℝ) 1) (t₂ : t ≤ T) (t₃ : 4*t*K ≤ 1) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    let Y := advect e 0 I (launch x e W)
    Bound (C₀ - Y - F) η →
    Bound (X ε - launch x e W) (t*η) →
    Bound (X (t+ε) - X t) (t*η) →
    (∀ s ∈ Ioo (0:ℝ) t,
      let A := advect e ((E κ p u).val s) ((B κ p D u).val s)
      Bound (X (s+ε) - launch x e W) η ∧ Bound (s • F) η ∧
      Bound (jump rate δ (X (s+ε)) - speed x e W rate (s+ε)) η ∧
      Bound (A (X (s+ε)) - Y) η ∧ Bound (s • (jump rate δ F - A F)) η) →
    Bound (t⁻¹ • (⇑(f t) - X t) - (C₀ - Y)) ((8*K+20)*η) := by
  intro rate X Y c n m w
  let χ := testShift X F ε
  have initial : f 0 = x₀ := r.evolution.equation.initial (Species.streaming ..) p

  have b (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
      Bound (defect a rate masses (E κ p u) (B κ p D u) δ f χ s)
        ((2*K+4)*η + K*size (discrepancy f χ s)) := by
    obtain ⟨w₁,w₂,w₃,w₄,w₅⟩ := w s hs
    have z := r.evolution.box s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right t₂ hs))
    exact reference_cost l hp v j k pk a₀ h₀ b₀ (Sample.initial_square z) (h₁ s hs)
      (eq s) (Ioo_subset_Ioo_right t₁.2 hs) δ _ _ w₁ w₂ c w₃ w₄ w₅
  have u := pulse_compare r pd (reference_smooth l hp v j) (reference_compact l v j rate)
    pk (by positivity : 0 ≤ (2*K+4)*η) t₃ ⟨t₁.1.le,t₂⟩ b
  refine remove_shift t₁.1 ?_ m c
  have i : size (discrepancy f χ 0) ≤ t*η := remove_start j initial b₀ n
  change Bound (discrepancy f χ t) (2*size (discrepancy f χ 0)+_) at u
  unfold discrepancy at u
  rw [show χ = testShift X F ε from rfl,shift_eval _ _ j (Ioc_subset_Icc_self t₁)] at u
  exact u.mono (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num)) le_rfl)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
