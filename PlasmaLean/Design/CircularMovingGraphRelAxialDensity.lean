/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialVolume

/-! # Current on a whole prescribed meridional slab -/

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

variable {W : Set Space}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {κ : ℝ≥0} {ρ φ w t : ℝ}

variable {τ b : ℝ} {d : Device τ b} {x₀ : Rel.Kernel.Zone d.a c 1}
    {y₀ : Rel.Kernel.Zone d.a c 0.9}
variable (r : MeteredRun d.v d.H x₀ y₀ ε P P₀ R N Q L s rate W C Λ tol)


def meridionalSlab (φ w : ℝ) := {z : Space | |transverse φ z| < w}

theorem meridional_meas (φ w : ℝ) : MeasurableSet (meridionalSlab φ w) := by
  apply measurableSet_lt _ measurable_const
  unfold transverse
  fun_prop

theorem densitySI_integrable (he : 0 < ε) (t : ℝ) : Integrable (densitySI r t) := by
  have m : Measurable (densitySI r t) := by
    rw [show densitySI r t = fun z => (ε * electricUnit ε) • density r t (Spatial.back z)
      from funext (density_restore r he t)]
    exact (measurable_const (a:=ε * electricUnit ε)).smul ((PlanarResponse.Opening.density_meas r).comp
      (show Measurable fun z => (t,Spatial.back z) by unfold Spatial.back; fun_prop))
  exact ((carriers_integrable r t).const_mul _).mono' m.aestronglyMeasurable
    (Eventually.of_forall (density_carriers r t))

theorem meridional_stock {E : Type*} [NormedAddCommGroup E] (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (sg : Singular L rate) (pl : 0 < Λ) (sz : 1 ≤ SI.light*Λ)
    (p : φ ∈ Icc 0 π) (pw : w ≤ 40*SI.light) (ht : t ∈ Icc 0 10)
    {F : Space → E} (i : Integrable F) {k₀ : ℝ} (pk : 0 < k₀)
    (m : ∀ z, ‖F z‖ ≤ k₀ * carriers (r.phase t z))
    (o : ∀ᵐ z, z ∉ MeteredRun.collar d.v (SI.light*Λ) (SI.light*13) → F z = 0) :
    (∫ z in meridionalSlab φ w, ‖F z‖) ≤
      16*k₀ * (twoRing κ ρ * (SI.light*Λ)) := by
  let S := MeteredRun.collar d.v (SI.light*Λ) (SI.light*13)
  have ms : MeasurableSet S := (collar_compact d.v (mul_pos light_pos pl) _).measurableSet
  have j := beam_slow φ
  have a : ∀ᵐ z, (meridionalSlab φ w).indicator (fun z => ‖F z‖) z ≤
      S.indicator (fun z => (4*k₀) * loadAt r (beam φ) t z) z := by
    filter_upwards [o] with z e
    by_cases g : z ∈ meridionalSlab φ w
    · rw [indicator_of_mem g]
      by_cases k : z ∈ S
      · rw [indicator_of_mem k,loadAt,← mul_assoc]
        refine (m z).trans ?_
        have b := beam_near (show |transverse φ z| ≤ 40*SI.light from le_trans (le_of_lt g) pw)
        exact mul_le_mul_of_nonneg_right (by nlinarith) (carrier_pos r t z)
      rw [indicator_of_notMem k,e k,norm_zero]
    rw [indicator_of_notMem g]
    apply indicator_nonneg
    intro y _
    exact mul_nonneg (by positivity) (mul_nonneg (j.range _).1 (carrier_pos r t _))
  rw [← integral_indicator (meridional_meas φ w)]
  refine (integral_mono_ae (i.norm.indicator (meridional_meas φ w))
    (((load_int r j t).const_mul _).indicator ms) a).trans ?_
  rw [integral_indicator ms,integral_const_mul]
  have f := (stock_geometry r j sg pl ht).trans
    (mul_le_mul_of_nonneg_left (PolarShape.beam_volume sh pr sz p) (by norm_num))
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 4*k₀)).trans_eq (by ring)

/-- Both halves enter with the norm of the full vector density.
The slab and the positive tolerance can be fixed before choosing a run. -/
theorem meridional_density (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ) (sz : 1 ≤ SI.light*Λ)
    (p : φ ∈ Icc 0 π) (pw : w ≤ 40*SI.light) (ht : t ∈ Icc 0 10) :
    (∫ z in meridionalSlab φ w, ‖densitySI r t z‖) ≤
      16*carrierSI * (twoRing κ ρ * (SI.light*Λ)) :=
  meridional_stock r sh pr sg pl sz p pw ht (densitySI_integrable r he t) carrierSI_pos
    (density_carriers r t) (off r he ht)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
