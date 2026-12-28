/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneForward

/-! # The signed charge per unit offset and its weak spatial derivative -/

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


variable {h u : ℝ} {f : ℝ → ℝ}

def forwardNet (t : ℝ) (z : Space) := if 0 < z 0 then netSI r t z else 0

def offsetNet (t : ℝ) := plane (forwardNet r t)

theorem forwardNet_int (t : ℝ) : Integrable (forwardNet r t) := by
  have m : MeasurableSet {z : Space | 0 < z 0} := measurableSet_lt measurable_const (by fun_prop)
  exact (net_integrable r t).indicator m

theorem offsetNet_int (t : ℝ) : Integrable (offsetNet r t) :=
  plane_int (forwardNet_int r t)

theorem test_net (sep : SeparatedBand v (SI.light*Λ) u)
    (cf : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) (s : tsupport f ⊆ Ioo (-u) u)
    (ht : t ∈ Icc 0 10) :
    (∫ z, forwardTest f z * netSI r t z) = ∫ x, f x * offsetNet r t x := by
  obtain ⟨B,a⟩ := cp.exists_bound_of_continuous cf.continuous
  rw [offsetNet,← plane_weight (forwardNet_int r t) cf.continuous.measurable a]
  apply integral_congr_ae
  filter_upwards [net_off r ht] with z b
  by_cases m : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  · rw [(forward_test sep cf s z m 0).1,forwardNet]
    split <;> simp
  simp [forwardNet,b m]

theorem test_flow (sep : SeparatedBand v (SI.light*Λ) u) (he : 0 < ε) (pl : 0 < Λ)
    (cf : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) (s : tsupport f ⊆ Ioo (-u) u)
    (ht : t ∈ Icc 0 10) :
    (∫ z, fderiv ℝ (forwardTest f) z (densitySI r t z)) = ∫ x, deriv f x * amperes r t x := by
  have cd := cf.continuous_deriv (by simp)
  obtain ⟨B,a⟩ := cp.deriv.exists_bound_of_continuous cd
  rw [amperes,← plane_weight (flow_slice r he pl ht).1 cd.measurable a]
  apply integral_congr_ae
  filter_upwards [off r he ht] with z b
  by_cases m : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  · exact (forward_test sep cf s z m _).2
  simp [flow,b m]

def chargeShift (t : ℝ) := offsetNet r t - offsetNet r 0

theorem shift_int (t : ℝ) : Integrable (chargeShift r t) :=
  (offsetNet_int r t).sub (offsetNet_int r 0)

/-- Testing the two continuity equations against the same transverse
primitive gives Gauss' law for the increment on the forward meridian. -/
theorem offset_gauss (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (sg : Singular L rate) (ready : Ready v W h Λ)
    (sep : SeparatedBand v (SI.light*Λ) u) (sub : Ioo (-u) u ⊆ band h (SI.light*Λ))
    (cf : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) (s : tsupport f ⊆ Ioo (-u) u)
    (ht : t ∈ Icc 0 10) :
    (∫ x, deriv f x * coulombs r t x) = -∫ x, f x * chargeShift r t x := by
  have h₀ : (0:ℝ) ∈ Icc 0 10 := by simp
  have a := net_window r sg (forward_smooth cf) ht
  rw [test_net r sep cf cp s ht,test_net r sep cf cp s h₀] at a
  obtain ⟨g,p,e⟩ := test_profile (mul_pos light_pos ready.1)
    (contDiff_infty_iff_deriv.mp cf).2 (tsupport_deriv_subset.trans (s.trans sub))
  have b : (∫ a in (0:ℝ)..t, ∫ z, fderiv ℝ (forwardTest f) z (densitySI r a z)) =
      ∫ a in (0:ℝ)..t, currentSI r (cut g) a := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have m : a ∈ Icc (0:ℝ) 10 := ⟨ha.1.le,ha.2.trans ht.2⟩
    rw [test_flow r sep he ready.1 cf cp s m,current_sections r he ready.1 p m,e]
  rw [b,meridian_balance r wall he ready p h₀ ht,flux_sections r wall ready.1 p h₀,
    flux_sections r wall ready.1 p ht,e] at a
  have i : (∫ x, deriv f x * coulombs r 0 x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [initial_flux r] with x hx
    rw [hx,mul_zero]
    rfl
  obtain ⟨B,q⟩ := cp.exists_bound_of_continuous cf.continuous
  have k (t : ℝ) : Integrable (fun x => f x * offsetNet r t x) :=
    (offsetNet_int r t).bdd_mul cf.continuous.measurable.aestronglyMeasurable (ae_of_all _ q)
  simp only [chargeShift,Pi.sub_apply,mul_sub]
  rw [integral_sub (k _) (k _)]
  linarith

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
