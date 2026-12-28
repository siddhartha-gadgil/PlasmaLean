/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowPhysical

/-! # Transport of carrier inventory restricted to the source collar -/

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


open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The derivative bound is measured with distance in light-seconds. -/
structure Slow (ψ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  range : ∀ x, ψ x ∈ Icc (0:ℝ) 1
  slope : ∀ x v, ‖fderiv ℝ ψ x v‖ ≤ ψ x / 20 * ‖v‖

def loadAt (ψ : Space → ℝ) (t : ℝ) (z : Space) :=
  ψ (Spatial.back z) * carriers (r.phase t z)

def stock (ψ : Space → ℝ) (t : ℝ) :=
  ∫ z in MeteredRun.collar v (SI.light*Λ) (SI.light*13), loadAt r ψ t z

theorem load_int (p : Slow ψ) (u : ℝ) : Integrable (loadAt r ψ u) := by
  have i := carriers_integrable r u
  have m : Continuous (ψ ∘ Spatial.back) :=
    p.smooth.continuous.comp (by unfold Spatial.back; fun_prop)
  apply i.mono' (m.aestronglyMeasurable.mul i.aestronglyMeasurable)
  filter_upwards with z
  change ‖loadAt r ψ u z‖ ≤ _
  rw [loadAt,Real.norm_of_nonneg (mul_nonneg (p.range _).1 (carrier_pos r u z))]
  exact mul_le_of_le_one_left (carrier_pos r u z) (p.range _).2

theorem stock_pos (p : Slow ψ) (u : ℝ) : 0 ≤ stock r ψ u :=
  integral_nonneg (fun _ => mul_nonneg (p.range _).1 (carrier_pos r u _))

theorem stock_le (p : Slow ψ) (sg : Singular L rate) (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    stock r ψ t ≤ 2 * volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)) :=
  (integral_mono (load_int r p t).restrict (carriers_integrable r t).restrict
    (fun z => mul_le_of_le_one_left (carrier_pos r t z) (p.range _).2)).trans
      (carriers_collar r sg pl ht).2

def exchange (ψ : Space → ℝ) (t : ℝ) :=
  ∫ z, fderiv ℝ ψ (Spatial.back z) (motion carrierWeight (r.phase t z))

theorem stock_eq (p : Slow ψ) (sg : Singular L rate) (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    stock r ψ t = stock r ψ 0 + ∫ u in (0:ℝ)..t, exchange r ψ u := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  have e : (∫ z in Sᶜ, loadAt r ψ t z) = ∫ z in Sᶜ, loadAt r ψ 0 z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem m.compl,ae_restrict_of_ae (carriers_bulk r ht)] with z a b
    rw [loadAt,loadAt,b a]
  have a := carrier_window r sg p.smooth ht
  change (∫ z, loadAt r ψ t z) = (∫ z, loadAt r ψ 0 z) + ∫ u in (0:ℝ)..t, exchange r ψ u at a
  rw [← integral_add_compl m (load_int r p t),← integral_add_compl m (load_int r p 0),
    e,add_right_comm (∫ z in S, loadAt r ψ 0 z)] at a
  exact add_right_cancel a

theorem exchange_le (p : Slow ψ) (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    ‖exchange r ψ t‖ ≤ stock r ψ t / 20 := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  rw [stock,← integral_div,← integral_indicator m]
  refine norm_integral_le_of_norm_le (((load_int r p t).div_const _).indicator m) ?_
  filter_upwards [motion_off r carrierWeight ht] with z hz
  by_cases e : z ∈ S
  · rw [indicator_of_mem e,loadAt]
    exact (p.slope _ _).trans ((mul_le_mul_of_nonneg_left (carrier_speed r t z)
      (div_nonneg (p.range _).1 (by norm_num))).trans_eq (by ring))
  rw [indicator_of_notMem e,hz e,map_zero,norm_zero]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
