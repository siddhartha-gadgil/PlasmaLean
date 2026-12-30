/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseAmbient

/-! # Projection formula for arbitrary local vacuum lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

include u in
theorem launch_solves (a : Motion i o Ψ) {Ω : Set Space} {Z : Space → Space}
    (op : IsOpen Ω) (s : closure (Exterior v W) ⊆ Ω)
    (c : ContDiffOn ℝ 1 Z Ω) (wall : ∀ x ∈ frontier W, Z =ᶠ[𝓝 x] 0)
    (h : component Ψ o Z = last a) :
    WallVacuum.Solves (Exterior v W)
      (fun A => -facePair (torusMap v.S v.w) (H+v.correction.Y) (last a) A)
      (frozen Z (H+v.correction.Y)) := by
  obtain ⟨Y,r,n,e⟩ := globalize u op s c wall
  have w : WallMotion i o Ψ W (component Ψ i Y) (component Ψ o Y) Y Y Y :=
    ⟨r,r,r,n,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨E,vac,sub,ej⟩ := u.pressure.2.2.1
  have d := launch_local e (H+v.correction.Y)
  refine ⟨(wall_launch_mem v u.wall.cp u.wall.inside vac sub r).ae_eq d,?_⟩
  intro T ht
  rw [← h,← label_local u e]
  refine Eq.trans ?_ (vacuum_work v u.ref u.axis u.reg u.last u.outer u.wall.op
    u.wall.cp u.wall.inside u.gap vac sub ej w ht)
  apply integral_congr_ae
  filter_upwards [d] with x hx
  rw [hx]

/-- The extension on the half-order space recovers the projection computed
from any C¹ lift defined near the gap, with the fixed-wall condition. -/
theorem projection (a : Motion i o Ψ) {Ω : Set Space} {Z : Space → Space}
    (op : IsOpen Ω) (s : closure (Exterior v W) ⊆ Ω)
    (c : ContDiffOn ℝ 1 Z Ω) (wall : ∀ x ∈ frontier W, Z =ᶠ[𝓝 x] 0)
    (h : component Ψ o Z = last a) :
    ∃ m : MemLp (frozen Z (H+v.correction.Y)) 2 (volume.restrict (Exterior v W)),
      WallVacuum.project (Exterior v W) (m.toLp _) = extension u (motion u a) := by
  have f := launch_solves u a op s c wall h
  rw [agreement]
  exact ⟨f.1,(f.unique (compact u)).unique (f.minimum (compact u)).1 (least u a)⟩

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
