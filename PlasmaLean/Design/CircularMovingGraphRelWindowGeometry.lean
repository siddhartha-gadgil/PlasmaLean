/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowStock

/-! # A uniform stock bound from the initial geometry alone -/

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

/-- The supremum in time is finite by the unweighted bound. The slow
variation of this window limits changes to half that supremum. -/
theorem twice_stock (p : Slow ψ) (sg : Singular L rate) (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    stock r ψ t ≤ 2 * stock r ψ 0 := by
  let E := stock r ψ '' Icc (0:ℝ) 10
  have n : E.Nonempty := ⟨_,mem_image_of_mem _ ht⟩
  have b : BddAbove E := ⟨_,by
    rintro a ⟨u,hu,rfl⟩
    exact stock_le r p sg pl hu⟩
  have bound (u) (hu : u ∈ Icc (0:ℝ) 10) : stock r ψ u ≤ sSup E :=
    le_csSup b (mem_image_of_mem _ hu)
  have z : 0 ≤ sSup E := (stock_pos r p t).trans (bound t ht)
  have step : sSup E ≤ stock r ψ 0 + sSup E / 2 := by
    apply csSup_le n
    rintro a ⟨u,hu,rfl⟩
    have f : ‖∫ s in (0:ℝ)..u, exchange r ψ s‖ ≤ sSup E / 20 * |u-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      have m := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 10 by simp) hu (Ioc_subset_Icc_self hs)
      exact (exchange_le r p pl m).trans (div_le_div_of_nonneg_right (bound s m) (by norm_num))
    rw [stock_eq r p sg pl hu]
    rw [sub_zero,abs_of_nonneg hu.1,Real.norm_eq_abs] at f
    have h := (le_abs_self _).trans f
    nlinarith [hu.2]
  linarith [bound t ht]

/-- The estimate is independent of the kinetic preparation and its cutoff. -/
theorem stock_geometry (p : Slow ψ) (sg : Singular L rate) (pl : 0 < Λ)
    (ht : t ∈ Icc 0 10) :
    stock r ψ t ≤ 4 * ∫ z in MeteredRun.collar v (SI.light*Λ) (SI.light*13), ψ (Spatial.back z) := by
  have c := collar_compact v (mul_pos light_pos pl) (SI.light*13)
  have a : Continuous (fun z => ψ (Spatial.back z)) :=
    p.smooth.continuous.comp (by unfold Spatial.back; fun_prop)
  have b := integral_mono_ae (load_int r p 0).restrict ((a.continuousOn.integrableOn_compact c).mul_const 2)
    (show loadAt r ψ 0 ≤ᵐ[volume.restrict _] (fun z => ψ (Spatial.back z) * 2) from by
      filter_upwards [ae_restrict_of_ae (carriers_initial r)] with z hz
      exact mul_le_mul_of_nonneg_left hz (p.range _).1)
  rw [integral_mul_const] at b
  apply (twice_stock r p sg pl ht).trans
  unfold stock
  linarith

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
