/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentBell

/-! # A size-independent weighted carrier bound in model coordinates -/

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
namespace Transit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


theorem all_stock (p : Slow ψ) (i : Integrable ψ) (sg : Singular L rate)
    (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    (∫ z, loadAt r ψ t z) ≤ 4 * ∫ z, ψ (Spatial.back z) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  have k : Integrable (fun z => ψ (Spatial.back z)) :=
    i.comp_smul (inv_ne_zero light_pos.ne')
  have a : (∫ z in Sᶜ, loadAt r ψ t z) ≤ 4 * ∫ z in Sᶜ, ψ (Spatial.back z) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (load_int r p t).restrict (k.restrict.const_mul _) ?_
    filter_upwards [ae_restrict_mem m.compl,ae_restrict_of_ae (carriers_bulk r ht),
      ae_restrict_of_ae (carriers_initial r)] with z e f b
    rw [loadAt,f e,mul_comm]
    exact mul_le_mul_of_nonneg_right (b.trans (by norm_num)) (p.range _).1
  rw [← integral_add_compl m (load_int r p t),← integral_add_compl m k,mul_add]
  exact add_le_add (stock_geometry r p sg pl ht) a

theorem model_stock (p : Slow ψ) (i : Integrable ψ) (sg : Singular L rate)
    (pl : 0 < Λ) (ht : t ∈ Icc 0 10) :
    (∫ z, ψ z * carriers (r.cells t z)) ≤ 4 * ∫ z, ψ z := by
  have e (F : Space → ℝ) :
      (∫ z, F (Spatial.back z)) = SI.light^3 * ∫ z, F z := by
    unfold Spatial.back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F light_pos.le,smul_eq_mul]
    simp [Space]
  have b := all_stock r p i sg pl ht
  change (∫ z, ψ (Spatial.back z) * carriers (r.cells t (Spatial.back z))) ≤
    4 * ∫ z, ψ (Spatial.back z) at b
  rw [e (fun z => ψ z * carriers (r.cells t z)),e ψ,mul_left_comm (4:ℝ)] at b
  exact le_of_mul_le_mul_left b (pow_pos light_pos _)


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
