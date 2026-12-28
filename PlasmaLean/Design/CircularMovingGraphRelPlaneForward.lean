/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneSeparation

/-! # A smooth half-plane test on the occupied region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


variable {f : ℝ → ℝ} {h d : ℝ}

def forwardTest (f : ℝ → ℝ) (z : Space) := smoothTransition (z 0) * f (z 1)

theorem forward_smooth (cf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (forwardTest f) := by
  apply ContDiff.mul
  · exact (smoothTransition.contDiff (n:=⊤)).comp (by fun_prop :
      ContDiff ℝ ∞ (fun z : Space => z 0))
  exact cf.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Space => z 1))

theorem forward_test (sep : SeparatedBand v d h) (cf : ContDiff ℝ ∞ f)
    (s : tsupport f ⊆ Ioo (-h) h) (z : Space)
    (m : z ∈ MeteredRun.collar v d (SI.light*13)) (u : Space) :
    forwardTest f z = (if 0 < z 0 then f (z 1) else 0) ∧
    fderiv ℝ (forwardTest f) z u = deriv f (z 1) * (if 0 < z 0 then u 1 else 0) := by
  by_cases k : z 1 ∈ tsupport f
  · have a := sep z m (s k)
    have c : Continuous (fun y : Space => y 0) := by fun_prop
    rcases lt_abs.mp a with p|p
    · let l := (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)
      have b : forwardTest f =ᶠ[𝓝 z] f ∘ l := by
        filter_upwards [(c.tendsto z).eventually (eventually_gt_nhds p)] with y hy
        rw [forwardTest,smoothTransition.one_of_one_le hy.le,one_mul]
        rfl
      rw [ite_eq_left (show 0 < z 0 by linarith),ite_eq_left (show 0 < z 0 by linarith),b.eq_of_nhds,
        b.fderiv_eq]
      have t := ((cf.differentiable (by simp) (l z)).hasDerivAt.comp_hasFDerivAt z l.hasFDerivAt).fderiv
      rw [t]
      simp [l]
    have b : forwardTest f =ᶠ[𝓝 z] 0 := by
      filter_upwards [(c.tendsto z).eventually (eventually_lt_nhds
        (by linarith : z 0 < 0))] with y hy
      rw [forwardTest,smoothTransition.zero_of_nonpos hy.le,zero_mul]
      rfl
    rw [b.eq_of_nhds,b.fderiv_eq]
    simp [show ¬ 0 < z 0 by linarith]
  have k' : z 1 ∉ tsupport (deriv f) := fun a => k (tsupport_deriv_subset a)
  have b : forwardTest f =ᶠ[𝓝 z] 0 := by
    have c : Continuous (fun y : Space => y 1) := by fun_prop
    filter_upwards [(c.tendsto z).eventually (notMem_tsupport_iff_eventuallyEq.mp k)] with y hy
    rw [forwardTest,show f (y 1) = 0 from hy,mul_zero]
    rfl
  rw [b.eq_of_nhds,b.fderiv_eq,(notMem_tsupport_iff_eventuallyEq.mp k).eq_of_nhds,
    (notMem_tsupport_iff_eventuallyEq.mp k').eq_of_nhds]
  simp

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
