/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceTensor
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceOff

/-! # Weak stress balance of the compact difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


theorem stress_work_integrable (J : Gaps u) (h : 0 < r) (e : Space)
    {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    Integrable (fun x => fderiv ℝ ψ x (stress J r x e)) := by
  apply ((c.continuous_fderiv one_ne_zero).clm_apply
    (stress_continuous J h e)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro k.isCompact ?_
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

namespace Tubes
variable (t : Tubes P r) (e : Space) {ψ : Space → ℝ}
  (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) (s : tsupport ψ ⊆ v.W)

include t c s
theorem work :
    ContDiff ℝ 1 (fun x => ψ x • stress J r x e) ∧
    ∀ x, fieldDiv (fun y => ψ y • stress J r y e) x =
      ⟪P.total r x,e⟫ * ψ x + fderiv ℝ ψ x (stress J r x e) := by
  have j (x) (hx : x ∈ tsupport ψ) : ContDiffAt ℝ 1 (fun y => stress J r y e) x :=
    row_diff ((pressure_smooth J t.positive).of_le (by simp)).contDiffAt
      (vessel_field t.positive (subset_closure (s hx))).1 e
  have l (x) (hx : x ∉ tsupport ψ) : (fun y => ψ y • stress J r y e) =ᶠ[𝓝 x]
      (fun _ => (0:Space)) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy,Pi.zero_apply,zero_smul]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases m : x ∈ tsupport ψ
    · exact c.contDiffAt.smul (j x m)
    exact contDiffAt_const.congr_of_eventuallyEq (l x m)
  intro x
  by_cases m : x ∈ tsupport ψ
  · rw [fieldDiv_smul (c.differentiable one_ne_zero x) ((j x m).differentiableAt one_ne_zero),
      QSRank.along,t.divergence (subset_closure (s m))]
    ring
  rw [fieldDiv,(l x m).fderiv_eq,image_eq_zero_of_notMem_tsupport m,
    fderiv_of_notMem_tsupport ℝ m]
  simp [divOp]

include k

theorem weak :
    (∫ x, ⟪P.total r x,e⟫ * ψ x) +
      (∫ x, fderiv ℝ ψ x (stress J r x e - reference v x e)) = 0 := by
  obtain ⟨g,m⟩ := t.work e c s
  obtain ⟨i,a⟩ := reference_weak v e ψ c k s
  have j := stress_work_integrable J t.positive e c k
  have l : Integrable (fun x => ⟪P.total r x,e⟫ * ψ x) volume :=
    ((((P.smooth t.positive).continuous.inner continuous_const).mul c.continuous
      ).integrable_of_hasCompactSupport k.mul_left)
  simp only [map_sub]
  rw [integral_sub j i,a,sub_zero,← integral_add l j]
  simp_rw [← m]
  exact integral_fieldDiv_eq_zero g k.smul_right

end Tubes

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
