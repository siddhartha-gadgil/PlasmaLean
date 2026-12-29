/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditGreen

/-! # The extended heights are precisely the weak normal traces -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (e : Strain u s) (k : Labels u s) {φ : Space → ℝ}

theorem core_trace (h : 0 < ρ) (x : s.V) (c : ContDiff ℝ 1 φ) :
    green (Core v) (coreField v ρ (s.j x)) (e.d₁ x) φ =
      -heightWork (movedPoint Ψ i) (k.f x) φ := by
  refine s.dense.induction_on (p:=fun x => green (Core v) (coreField v ρ (s.j x))
    (e.d₁ x) φ = -heightWork (movedPoint Ψ i) (k.f x) φ) x
    (isClosed_eq (continuous_green v.dom.ci c (by fun_prop) e.d₁.continuous)
      (continuous_work u.reg i c.continuous k.f.continuous).neg) ?_
  intro a
  rw [s.lift,core_mass h,e.eq₄,k.inner]
  have d := valid a
  have m := u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci (c.smul d.cx)
  erw [u.inner,smooth_work u.reg (labels a u.reg u.ref.oo).1.continuous d.first φ] at m
  exact (green_smooth v.dom.ci d.cx c).trans m

theorem shell_trace (h : 0 < σ) (x : s.V) (c : ContDiff ℝ 1 φ) :
    green (Middle v) (shellField v σ (s.j x)) (e.d₂ x) φ =
      heightWork (movedPoint Ψ i) (k.f x) φ - heightWork (movedPoint Ψ o) (k.g x) φ := by
  refine s.dense.induction_on (p:=fun x => green (Middle v) (shellField v σ (s.j x))
    (e.d₂ x) φ = heightWork (movedPoint Ψ i) (k.f x) φ -
      heightWork (movedPoint Ψ o) (k.g x) φ) x
    (isClosed_eq (continuous_green (cp_middle v) c (by fun_prop) e.d₂.continuous)
      ((continuous_work u.reg i c.continuous k.f.continuous).sub
        (continuous_work u.reg o c.continuous k.g.continuous))) ?_
  intro a
  rw [s.lift,shell_mass h,e.eq₅,k.inner,k.outer]
  have d := valid a
  have m : (∫ x in core v.S v.w \ core v.R v.z, fieldDiv (fun z => φ z • Y a z) x) =
      movedFlux Ψ i (fun z => φ z • Y a z) - movedFlux Ψ o (fun z => φ z • Y a z) := by
    erw [← u.outer,← u.inner,← image_sdiff Ψ.injective,
      u.reg.div_change (u.ref.dom.oo.measurableSet.diff u.ref.dom.oi.measurableSet) (c.smul d.cy)]
    exact shell_gauss i o u.ref.oi u.ref.oo u.ref.dom.ci u.ref.dom.co u.axis u.ref.nest
      (flux_divergence (u.reg.smooth.of_le (by norm_num)) u.reg.invert (c.smul d.cy)).1
  rw [smooth_work u.reg (labels a u.reg u.ref.oo).1.continuous d.inner φ,
    smooth_work u.reg (labels a u.reg u.ref.oo).2.2.1.continuous d.outer φ] at m
  exact (green_smooth (cp_middle v) d.cy c).trans m

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
