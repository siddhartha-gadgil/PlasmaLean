/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeMotion
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassicalEquations

/-! # A smooth displacement supplies every spatial representative -/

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

variable (e : Strain u s) (k : Audit.Labels u s)

theorem normal_label {V : Space → Space} {f : Label}
    (r : RegularMove Ψ) (c : ContDiff ℝ 1 V) (h : Audit.component Ψ i V = f) :
    OnFace i f := by
  subst f
  refine ⟨(c.continuous.comp (r.point_smooth i).continuous).inner
    (r.normal_smooth i).continuous,?_⟩
  intro x y b
  simp only [Audit.component,movedPoint,b,movedNormal_descends Ψ i x y b]

theorem smooth_state (a : Motion i o Ψ) (m : ContDiff ℝ 2 (X a))
    (n : ContDiff ℝ 2 (Y a)) {Z : Space → Space} (c : ContDiff ℝ 1 Z)
    (z : (e.B₃ (s.i a) : Space → Space) =ᵐ[volume.restrict (Exterior v W)] Z) :
    Nonempty (Spatial u s e k (s.i a)) := by
  have h := valid a
  have m₁ : (e.B₁ (s.i a) : Space → Space) =ᵐ[volume.restrict (Core v)] frozen (X a) v.F := by
    rw [e.eq₁]
    exact (frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first h.cx
      v.coreVac.contDiffOn).coeFn_toLp
  have m₂ : (e.B₂ (s.i a) : Space → Space) =ᵐ[volume.restrict (Middle v)] frozen (Y a) v.G := by
    rw [e.eq₂]
    exact (frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) h.cy v.shellVac.contDiffOn).coeFn_toLp
  have d₁ : (e.d₁ (s.i a) : Space → ℝ) =ᵐ[volume.restrict (Core v)] fieldDiv (X a) := by
    rw [e.eq₄]
    exact (mem v.dom.ci (continuous_fieldDiv h.cx)).coeFn_toLp
  have d₂ : (e.d₂ (s.i a) : Space → ℝ) =ᵐ[volume.restrict (Middle v)] fieldDiv (Y a) := by
    rw [e.eq₅]
    exact (mem (cp_middle v) (continuous_fieldDiv h.cy)).coeFn_toLp
  obtain ⟨a₁⟩ := Gauge.exists_of_motion (WallPath.inner_side v) m m₁ d₁
  obtain ⟨a₂⟩ := Gauge.exists_of_motion (WallPath.middle_side u) n m₂ d₂
  refine ⟨a₁,a₂,⟨Z,0,c,contDiff_const,z,Lp.coeFn_zero _ _ _⟩,first a,last a,
    normal_label u.reg h.cx (funext h.first),normal_label u.reg h.cy (funext h.outer),?_,?_⟩
  · rw [k.inner]
    exact (surface_mem (normal_label u.reg h.cx (funext h.first)).1).coeFn_toLp
  rw [k.outer]
  exact (surface_mem (normal_label u.reg h.cy (funext h.outer)).1).coeFn_toLp

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
