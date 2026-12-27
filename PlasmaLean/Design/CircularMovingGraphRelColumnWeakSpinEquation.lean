/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinSmall

/-! # Strong recovery of the planar kinetic equation with its physical source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {η R : ℝ} {K : Set Y} {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- Residual of the spatially smoothed density under the original
transport field, angular rate and unsmoothed reaction. The time derivative
on the annulus is supplied by `signal_trace`. -/
def defect (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b : ℝ) (z : ℝ × Y) :=
  let U := averaged r i a b z.1
  activity r Q i α a b z.1 z.2 +
    fderiv ℝ U z.2 (speciesFlow r i z.1 z.2) -
    α / ‖z.2.2‖^3 * angular U z.2 - slice (Q i) z.1 z.2

theorem source_recovery (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (k : IsCompact K) (b : ScalePath) :
    SmallL1 (zone T K) (fun n z =>
      sweep (slice (Q i) z.1) (b.k n) z.2 - slice (Q i) z.1 z.2) := by
  refine small (F:=fun n t y => sweep (slice (Q i) t) (b.k n) y - slice (Q i) t y)
    k (fun n => ?_) ?_
  · have v := confined_source r src i
    exact (v.smooth (rectangle_smooth _ _).continuous
      (rectangle_compact (mul_pos (b.window n).1 (b.positive n)) (b.positive n))).sub v
  simpa only [pow_one] using b.source src i k (Or.inl rfl)

/-- One sequence for all six equations on the specified annulus. In
particular, this does not require a comparison field cut off at a wave
front, or any spatial derivative of the physical three-dimensional field. -/
theorem approximation (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact K) (pe : 0 < η) (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R) :
    ∃ b : ScalePath, (∀ n, b.δ n < η) ∧ ∀ i,
      SmallL1 (zone T K) (fun n => defect r Q i (rate i) (b.a n*b.δ n) (b.δ n)) := by
  obtain ⟨b,v,h,w⟩ := path r rate p law k pe s
  refine ⟨b,v,fun i => ?_⟩
  have pa n := mul_pos (b.window n).1 (b.positive n)
  have f := confined_phase r i
  have d := small (F:=fun n t => driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t))
    k (fun n => f.drift (rectangle_smooth _ _) (rectangle_compact (pa n) (b.positive n))
      (confined_flow r i)) (h i)
  let H := fun j n => remainder (speciesPhase r i) (rate i) (b.a n*b.δ n) (b.δ n) j
  have u := SmallL1.sum Finset.univ (U:=fun j n => Function.uncurry (H j n)) fun j =>
    smaller (F:=H j) k (fun n => confined f (species_local r i)
      (rate i) (pa n) (b.positive n) j) (w i j)
  apply ((d.add u).add (source_recovery r src i k b)).congr
  intro n
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)] with z ht hx
  have m := signal_split r i (rate i) (pa n) (b.positive n) z.1
    (Ioc_subset_Icc_self ht) (slice (Q i) z.1) z.2
  have y := softRate_eq (rate i) (b.positive n)
    (show b.δ n ≤ ‖z.2.2‖ by linarith [v n,(s _ hx).1])
  simp only at m
  simp only [defect,averaged,activity,m,y,H,remainder,Function.uncurry,ScalePath.k]
  ring

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
