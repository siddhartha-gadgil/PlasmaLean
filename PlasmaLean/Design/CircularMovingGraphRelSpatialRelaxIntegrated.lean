/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxDiffusion

/-! # Spatial integrals of a weighted velocity component -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

theorem support_integral {g : Space → ℝ} {U : Set Space} (m : MeasurableSet U)
    (v : ∀ x, x ∉ U → g x = 0) :
    (∫ x, g x) = ∫ x in U, g x := by
  rw [← integral_indicator m]
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases h : x ∈ U
    · exact (indicator_of_mem h g).symm
    rw [indicator_of_notMem h,v x h])

theorem support_bound {g : Space → ℝ} {U : Set Space} {K : ℝ} (u : IsCompact U)
    (v : ∀ x, x ∉ U → g x = 0) (l : ∀ x, ‖g x‖ ≤ K) :
    ‖∫ x, g x‖ ≤ volume.real U * K := by
  rw [support_integral u.measurableSet v,← smul_eq_mul,← setIntegral_const]
  exact norm_integral_le_of_norm_le (integrableOn_const u.measure_lt_top.ne) (ae_of_all _ l)

theorem product_bound {u : Space → Cell} (b : ∀ x, Box M (u x))
    {D A : ℝ} (q : Probe a B) (pb : 0 ≤ B)
    (i : Fin 6) (k : ∀ p, |h p| ≤ A) (out : ∀ p, D < ‖p‖ → h p = 0) (x : Space) :
    ‖a x * sample i h (u x)‖ ≤ B * (volume.real (closedBall (0:Space) D) * (M*A)) := by
  rw [norm_mul]
  exact mul_le_mul (q.value x) (sample_bound (b x) i k out) (norm_nonneg _) pb

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

variable (w : Window) (n : ℕ) (E : Space)

theorem product_finite (q : Probe a B) (ka : HasCompactSupport a) (i : Fin 6) (t : ℝ) :
    Integrable (fun z => a z * sample i (w.component n (masses i) E) (r.cells t z)) := by
  have c := sample_cont i (w.component_smooth n (masses_pos i) E).continuous
    (w.component_compact n _ _)
  have m : StronglyMeasurable (r.cells t) :=
    r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id)
  exact (q.smooth.continuous.integrable_of_hasCompactSupport ka).mul_bdd
    (c.comp_stronglyMeasurable m).aestronglyMeasurable
    (ae_of_all _ fun z => sample_bound (r.traces.box t z) i
      (w.component_bound n (masses_pos i) E) (fun _ h => w.component_large n h.le))

theorem integrated_diffusion (q : Probe a B) (ka : HasCompactSupport a)
    (i : Fin 6) (ht : t ∈ Icc (0:ℝ) 10) :
    let h := fun j => w.component j (masses i) E
    (∫ z, diffusion (fun j p => α j/p^3) r.cells (trial i a (h n)) t z) =
      -(w.strength (α i)) *
        (moment i a (h n) r.cells t - moment i a (h (n+1)) r.cells t) := by
  intro h
  unfold moment
  rw [← integral_sub (product_finite r w n E q ka i t) (product_finite r w (n+1) E q ka i t),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => angular_cell w n E ht z (r.cells t z) α i a)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
