/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularFeedback

/-! # Combined comparison criterion with the angular initial layer removed -/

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

theorem reference_cost {K L η : ℝ} {a : Source (charges e) T ρ M N P G}
    (k : Cost G (charges e) T ρ M N P L K) (p : 0 ≤ K)
    (a₀ : MemLp (⇑x₀) 2 ν) (h₀ : Truncated L x₀)
    (b₀ : ⇑x₀ =ᵐ[ν] launch x e W) (a₁ : MemLp (⇑(f s)) 2 ν)
    (h₁ : Truncated L (f s)) {C₀ : Phase → ℝ} {I : Space → Space}
    (eq : collision a s x₀ =ᵐ[ν] C₀)
    (ps : s ∈ Ioo (0:ℝ) 1) (δ : ℝ) (D H : Flight.Field) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    let A := advect e (D.val s) (H.val s)
    let Y := advect e 0 I (launch x e W)
    Bound (X (s+ε) - launch x e W) η →
    Bound (s • F) η →
    Bound (C₀ - Y - F) η →
    Bound (jump rate δ (X (s+ε)) - speed x e W rate (s+ε)) η →
    Bound (A (X (s+ε)) - Y) η →
    Bound (s • (jump rate δ F - A F)) η →
    Bound (defect a rate masses D H δ f (testShift X F ε) s)
      ((2*K+4)*η + K*size (discrepancy f (testShift X F ε) s)) := by
  intro rate X A Y n z w Δ f₁ y
  rw [reference_defect l hp v j ps D H δ f C₀ I]
  have u := shifted_gain k p a₀ h₀ b₀ a₁ h₁ eq j (Ioo_subset_Icc_self ps) n z
  exact ((((u.add w).add Δ).sub f₁).add y).mono (by unfold X; ring_nf; exact le_rfl)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
