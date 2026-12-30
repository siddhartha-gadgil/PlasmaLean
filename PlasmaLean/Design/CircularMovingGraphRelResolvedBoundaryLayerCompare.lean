/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerForce

/-! # The initial angular reference with bounded first-order error -/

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

open Discrepancy.Exterior (Lift)
variable {r : Preparation} {c e R₀ C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} {α : Fin 6 → ℝ}
  {T ρ M N P L R : ℝ} {G : ℝ → Cell → Cell} {p : 0 ≤ T}
  {x₀ : Total} {u₀ : MaxwellGroup.State}
  {f : ℕ → ℝ → Total} {D : ℕ → Flight.Field}
  {κ : ℕ → MaxwellGroup.Kernel} {u : ℕ → MaxwellGroup.History T}
  {γ : ℕ → ℝ} {h : ∀ i : Fin 6, Measurable (fun r : ℝ => α i/r^3)}
  {a : ℕ → Source (charges e) T ρ M N P G}
  {C₀ : Phase → ℝ} {I : Space → Space}



theorem uniform_compare
    (l : SpatialLaunch x e R₀ C K Ω W) (hp : ∀ i, 0 ≤ α i)
    (r : ∀ n, Pulse (a n) h masses masses_pos (κ n) p (D n) (γ n) R x₀ u₀ (u n) (f n))
    (pd : ∀ n, 0 < γ n) (tend : Tendsto γ atTop (𝓝 0))
    {k η t : ℝ} (cost : Cost G (charges e) T ρ M N P L k) (pk : 0 ≤ k) (long : 1 ≤ T)
    (a₀ : MemLp (⇑x₀) 2 ν) (h₀ : Truncated L x₀)
    (b₀ : ⇑x₀ =ᵐ[ν] launch x e W)
    (h₁ : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) 1, Truncated L (f n s))
    (eq : ∀ n s, collision (a n) s x₀ =ᵐ[ν] C₀)
    (m : 0 < η) (ht : t ∈ Ioc (0:ℝ) 1) (s : 4*t*k ≤ 1) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    let Y := advect e 0 I (launch x e W)
    Bound (C₀ - Y) η →
    (∀ᶠ n : ℕ in atTop, ∀ s ∈ Ioo (0:ℝ) t, ∀ r : ℝ, 0 < r →
      Bound (X r - launch x e W) η ∧
      Bound (advect e ((E (κ n) p (u n)).val s) ((B (κ n) p (D n) (u n)).val s) (X r) - Y) η) →
    ∀ᶠ n in atTop, Bound (t⁻¹ • (⇑(f n t) - X t)) ((8*k+20)*η+η) := by
  intro rate X Y c g
  obtain ⟨ε,pε,v₁,v₂⟩ := endpoint_shift l hp m ht.1 zero_lt_one
  have d : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tend,Eventually.of_forall pd⟩
  filter_upwards [g,h₁,d.eventually (mismatch_near l hp pε.1 m)] with n e z w
  have trunc (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :=
    z s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hs))
  have o := approximate l hp zero_profile pε.1 (r n) (pd n) cost pk a₀ h₀ b₀
    trunc (eq n) m ht (ht.2.trans long) s (I:=I) (by rwa [sub_zero]) v₁ v₂
  have m' : Bound (t⁻¹ • (⇑(f n t) - X t) - (C₀ - Y)) ((8*k+20)*η) := by
    apply o
    intro s hs A
    have y := e s hs (s+ε) (add_pos hs.1 pε.1)
    refine ⟨y.1,?_,w _ hs.1.le,y.2,?_⟩
    · rw [smul_zero]
      exact zero_bound m.le
    · unfold A
      rw [zero_drift,smul_zero]
      exact zero_bound m.le
  simpa only [sub_add_cancel] using m'.add c

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
