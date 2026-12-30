/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationHarmonic

/-! # The scalar Laplacian after matching first jets on a vacuum sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

open GraphJet

theorem lap_same (c : ContDiff ℝ 2 u) (a : ContDiff ℝ 2 v)
    (h : fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ v) x) :
    lap u x = lap v x := by
  have r : fderiv ℝ (gradient u) x = fderiv ℝ (gradient v) x := by
    ext1 t
    exact ext_inner_right ℝ fun w => by rw [hessian c.contDiffAt,h,hessian a.contDiffAt]
  rw [GraphJet.lap,GraphJet.lap,fieldDiv,fieldDiv,r]

theorem Data.harmonic_glue (p : Data D U B)
    (a : ∀ x ∈ frontier D, Retraction (frontier D) B X d x)
    (c : ContDiff ℝ 2 u) (k : ContDiff ℝ 2 v)
    (m : EqOn u v (frontier D)) (l : EqOn (gradient u) (gradient v) (frontier D))
    (g : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ D → lap u y = 0)
    (f : ∀ x ∈ frontier D, lap v x = 0) :
    ContDiff ℝ 2 (D.piecewise u v) ∧
      lap (D.piecewise u v) = D.piecewise (lap u) (lap v) := by
  have t : EqOn (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ v)) (frontier D) := by
    intro x hx
    have z := lap_zero c hx.1 (g x (p.incl hx))
    exact hessian_inj c.contDiffAt k.contDiffAt ((a _ hx).match_jet
      (lap_jet c.contDiffAt z) (lap_jet k.contDiffAt (f x hx)) l)
  obtain ⟨s,_,q⟩ := glue_two c k m (fun _ h => grad_inj (l h)) t
  refine ⟨s,?_⟩
  funext x
  by_cases b : x ∈ D
  · rw [piecewise_eq_of_mem _ _ _ b]
    exact lap_same s c (by rw [q,piecewise_eq_of_mem _ _ _ b])
  rw [piecewise_eq_of_notMem _ _ _ b]
  exact lap_same s k (by rw [q,piecewise_eq_of_notMem _ _ _ b])

theorem Data.scalar (p : Data D U B)
    (c : ContDiff ℝ 2 u) (t : ContDiff ℝ 13 v)
    (m : EqOn u v (frontier D)) (l : EqOn (gradient u) (gradient v) (frontier D))
    (g : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ D → lap u y = 0) :
    ∃ w : Space → ℝ, ContDiff ℝ 3 w ∧ EqOn w u U := by
  obtain ⟨X,d,s,a⟩ := p.frame
  obtain ⟨b,f,k,h,r,o⟩ := correct_order 4 3 t (s.of_le (by norm_num))
  have e (x : Space) (hx : x ∈ frontier D) := r x (a x hx).z
  have z (x : Space) (hx : x ∈ frontier D) := o x (a x hx).unit
  have y : EqOn u b (frontier D) := fun x hx => (m hx).trans (e x hx).1.symm
  have q : EqOn (gradient u) (gradient b) (frontier D) :=
    fun x hx => (l hx).trans (e x hx).2.symm
  have j (x : Space) (hx : x ∈ frontier D) : lap b x = 0 := by
    rw [(z x hx).self_of_nhds,(a x hx).z,zero_pow (by norm_num),zero_mul]
  obtain ⟨ca,aa⟩ := p.harmonic_glue a c (k.of_le (by norm_num)) y q g j
  have reg := blown (s.of_le (by norm_num)) h (fun x hx => (a x hx).z)
  have smooth (x : Space) (hx : x ∈ U) : ContDiffAt ℝ 3 (D.piecewise u b) x := by
    refine poisson_step (n:=2) le_rfl ca.contDiffAt (reg.contDiffAt.congr_of_eventuallyEq ?_)
    rw [aa]
    filter_upwards [p.other z x hx,g x hx] with w hw gw
    by_cases n : w ∈ D
    · rw [piecewise_eq_of_mem _ _ _ n,gw n,indicator_of_notMem (notMem_compl_iff.mpr n)]
    rw [piecewise_eq_of_notMem _ _ _ n,indicator_of_mem (mem_compl n)]
    exact hw n
  obtain ⟨w,cw,_,_,ew⟩ := localized (n:=3) p.cp isOpen_univ (subset_univ _) smooth
  refine ⟨w,cw,?_⟩
  intro x hx
  rw [(ew x hx).self_of_nhds]
  by_cases n : x ∈ D
  · rw [piecewise_eq_of_mem _ _ _ n]
  rw [piecewise_eq_of_notMem _ _ _ n]
  exact (y ⟨p.sub hx,fun h => n (interior_subset h)⟩).symm

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
