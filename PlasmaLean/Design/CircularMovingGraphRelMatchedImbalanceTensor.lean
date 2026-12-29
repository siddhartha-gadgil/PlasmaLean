/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceReference

/-! # The compact symmetric stress difference, localized by a cutoff -/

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


def tensor (J : Gaps u) (r : ℝ) (χ : Space → ℝ) (x e : Space) :=
  χ x • (stress J r x e - reference v x e)

theorem tensor_symm (J : Gaps u) (r : ℝ) (χ : Space → ℝ) (x e t : Space) :
    ⟪tensor J r χ x e,t⟫ = ⟪e,tensor J r χ x t⟫ := by
  rw [tensor,tensor,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    stress,reference,row_symm,row_symm]

theorem tensor_compact (J : Gaps u) (r : ℝ) {χ : Space → ℝ} (k : HasCompactSupport χ) (e : Space) :
    HasCompactSupport (fun x => tensor J r χ x e) := k.smul_right

theorem row_continuous {s : Space → ℝ} (b : Continuous s) (t : Continuous B) (e : Space) :
    Continuous (fun y => row (s y) (B y) e) :=
  ((b.add (continuous_const.mul (t.inner t))).smul continuous_const).sub
    (((continuous_const (y:=e)).inner (𝕜:=ℝ) t).smul t)

theorem stress_continuous (J : Gaps u) (h : 0 < r) (e : Space) :
    Continuous (fun x => stress J r x e) :=
  row_continuous (pressure_smooth J h).continuous
    ((smooth_field h (self_local v)).continuous.add v.field_continuous) e

theorem Profiles.tensor_integrable (P : Profiles J) (h : 0 < r) {χ : Space → ℝ}
    (c : Continuous χ) (k : HasCompactSupport χ) (e : Space) :
    Integrable (fun x => tensor J r χ x e) := by
  let T (p : ℝ) (B : Space → Space) (x : Space) :=
    χ x • (stress J r x e - row p (B x) e)
  have i (p : ℝ) (B : Space → Space) (j : Continuous B) : Integrable (T p B) :=
    (c.smul ((stress_continuous J h e).sub (row_continuous continuous_const j e))
      ).integrable_of_hasCompactSupport k.smul_right
  have eq : (fun x => tensor J r χ x e) =
      (inside v).piecewise (T 32 P.P)
        ((outsideRegion v).piecewise (T 28.8 P.Q) (T 0 (v.H+v.v.correction.Y))) := by
    funext x
    unfold tensor reference T TraceVacuum.pressure TraceVacuum.field
    by_cases m : x ∈ inside v
    · rw [piecewise_eq_of_mem _ _ _ m,piecewise_eq_of_mem _ _ _ m,piecewise_eq_of_mem _ _ _ m,
        P.core (subset_closure m)]
    rw [piecewise_eq_of_notMem _ _ _ m,piecewise_eq_of_notMem _ _ _ m,
      piecewise_eq_of_notMem _ _ _ m]
    by_cases n : x ∈ outsideRegion v
    · rw [piecewise_eq_of_mem _ _ _ n,piecewise_eq_of_mem _ _ _ n,piecewise_eq_of_mem _ _ _ n,
        P.shell ⟨subset_closure n,m⟩]
    rw [piecewise_eq_of_notMem _ _ _ n,piecewise_eq_of_notMem _ _ _ n,piecewise_eq_of_notMem _ _ _ n]
  rw [eq]
  exact Integrable.piecewise v.v.dom.oi.measurableSet.nullMeasurableSet
    (i 32 P.P P.inner.left.continuous).integrableOn
    (Integrable.piecewise v.v.dom.oo.measurableSet.nullMeasurableSet
      (i 28.8 P.Q P.inner.right.continuous).integrableOn
      (i 0 _ (v.field_continuous.add v.v.correction.cy.continuous)).integrableOn).integrableOn

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
