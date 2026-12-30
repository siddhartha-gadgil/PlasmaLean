/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressRepresentatives

/-! # Recovery of both strong momentum equations and continuity of the sheet defects -/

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

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable {e : Strain u s} {k : Audit.Labels u s} {x : s.V} {w : Dilation.KineticSpace v}

variable {u s} (a : Spatial u s e k x)

theorem Spatial.bulk_eq (hr : 0 < ρ) (hs : 0 < σ) (h : Audit.Represents s.j x w) :
    a.bulk w := by
  obtain ⟨u₁,u₂,_⟩ := tangential u s e k ((tractions_iff u s e k hr hs _ _).mpr h)
  refine ⟨Gauge.bulk (WallPath.inner_side v) ?_ a.core ?_,Gauge.bulk (WallPath.middle_side u)
    (middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo) a.shell ?_⟩
  · rw [v.dom.oi.interior_eq]
    exact ae_restrict_mem v.dom.oi.measurableSet
  · intro Y c b
    have y := interior_motion u c (show ContDiff ℝ 1 (0 : Space → Space) from contDiff_const)
      b (by simp)
    exact u₁ Y c (funext y.first)
  intro Y c b
  have y := interior_motion u (show ContDiff ℝ 1 (0 : Space → Space) from contDiff_const)
    c (by simp) b
  exact u₂ Y c (funext y.inner) (funext y.outer)

include u in
theorem jump_continuous : Continuous (normalJump (movedPoint Ψ i) (movedNormal Ψ i) v.F v.G) ∧
    Continuous (normalJump (movedPoint Ψ o) (movedNormal Ψ o) v.G (H+v.correction.Y)) := by
  rw [u.first,u.last]
  exact jump_reg u

theorem Spatial.jumps : OnFace i a.first ∧ OnFace o a.last :=
  ⟨mismatch_face u.reg (jump_continuous (u := u)).1
    (a.core.on_face u.reg (WallPath.inner_side v) (faces u).1 _ _)
    (a.shell.on_face u.reg (WallPath.middle_side u) (faces u).2.1 _ _) a.f,
   mismatch_face u.reg (jump_continuous (u := u)).2
    (a.shell.on_face u.reg (WallPath.middle_side u) (faces u).2.2.1 _ _)
    (trace_face u.reg (WallPath.outer_side u) (faces u).2.2.2 a.gap _ _) a.g⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
