/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTotal

/-! # The electric comparison at each fixed time -/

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

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

def fieldBound (i : Fin 6) (e M P D T : ℝ) (par : Parameters) :=
  ‖charges e i‖ * Energy.fieldLimit e M P D T par

def upperTerms (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b η P₀ L₀ : ℝ)
    (W W' : ℝ → Y × Y → ℝ) (t : ℝ) :=
  let F := speciesPhase r i t
  let k := rectangle a b
  let V := speciesFlow r i t
  upper α η L₀ (fieldBound i e M P D T par) P₀ (W t) (W' t) V (averaged r i a b t)
    (sweep (slice (Q i) t) k) (driftError F k V) (spinError F k (softRate α b))

theorem upper_slice (test : Test T η P₀ L₀ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (p : 0 < α) (pa : 0 < a) (pb : 0 < b) (q : b ≤ η)
    {t : ℝ} (h : t ∈ Icc 0 T)
    (j : Integrable (upperTerms r Q i α a b η P₀ L₀ W W' t)) :
    (∫ x, pairedTerms r Q i α a b η (radius η) W W' t x) ≤
      ∫ x, upperTerms r Q i α a b η P₀ L₀ W W' t x := by
  have g := (space_paired r src i α pa pb η (radius_smooth η) (radius_pos η)
    (radius_radial η) test.continuous test.continuous_dt (test.compact.prod test.compact)
    test.off h (test.smooth t h)).1
  have k : HasCompactSupport (W t) := HasCompactSupport.intro (test.compact.prod test.compact)
    (fun x l => (test.off t h x l).1)
  have m : Measurable (fun z => signalE r (t,z)) :=
    (signal_meas r).1.comp (measurable_const.prodMk measurable_id)
  have v (z : ℝ) : ‖charges e i • signalE r (t,z)‖ ≤ fieldBound i e M P D T par := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (signal_bound r t h z).1 (norm_nonneg _)
  obtain ⟨l,eq⟩ := adjusted_integral (test.band t h) (test.smooth t h) k
    (W' t) (coefficient α b) (averaged r i a b t) (averaged_smooth r i pa pb t)
    e i (fun z => signalB r (t,z)) m (fun z => (signal_bound r t h z).1)
    (sweep (slice (Q i) t) (rectangle a b))
    (driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t))
    (spinError (speciesPhase r i t) (rectangle a b) (softRate α b)) g
  exact eq.le.trans (integral_mono l j (upper_bound (test.band t h) p pb q v _ _ _ _ _ _))

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
