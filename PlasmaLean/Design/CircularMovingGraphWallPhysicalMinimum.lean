/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallPhysical
public import PlasmaLean.Design.CircularMovingGraphWallVacuum

/-! # All-mode wall bounds with the unique least-energy vacuum response -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W Ω : Set Space} {l μ p q C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H X Y Z : Space → Space} {f g : Label}
    (v : TraceVacuum l j A B G F)

/-- The vacuum moment problem depends only on the outer normal displacement.
Its unique minimizer gives the same lower estimate and half-order control
as the abstract test problem. -/
theorem wall_minimum (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mi : movedPoint Ψ i = torusMap v.R v.z) (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (ow : IsOpen W) (cw : IsCompact (closure W)) (inside : closure W ⊆ interior K)
    (gap : closure (core v.S v.w) ⊆ W)
    (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (lower : WallLower v H i o Ψ W C)
    (d : WallMotion i o Ψ W f g X Y Z) :
    ∃! T : ShellL2 (W \ core v.S v.w),
      WallVacuum.Least (W \ core v.S v.w)
        (fun a => -facePair (torusMap v.S v.w) (H+v.correction.Y) g a) T ∧
      let E := wallMagnetic v W X Y T
      E/2 + weightedRow i f f + weightedRow o g g ≤ E +
        Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
        Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g ∧
      i.loadHalf f + o.loadHalf g ≤ C*E := by
  have ct : IsCompact (closure (W \ core v.S v.w)) :=
    cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have sol : WallVacuum.Solves (W \ core v.S v.w)
      (fun a => -facePair (torusMap v.S v.w) (H+v.correction.Y) g a)
      (frozen Z (H+v.correction.Y)) :=
    ⟨wall_launch_mem v cw inside vac sub d.cz, fun _ ca =>
      vacuum_work v r axis reg mo eo ow cw inside gap vac sub ej d ca⟩
  obtain ⟨T,least,uniq⟩ := sol.unique ct
  refine ⟨T,⟨least,?_⟩,fun z hz => uniq z hz.1⟩
  obtain ⟨cf,pf,cg,pg⟩ := d.labels reg
  exact lower f g _ cf pf cg pg (wall_physical v r axis reg mi mo ei eo ow cw inside gap
    vac sub ej d least.1.1 (fun a ca => (least.1.2 a ca).trans (sol.2 a ca).symm))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
