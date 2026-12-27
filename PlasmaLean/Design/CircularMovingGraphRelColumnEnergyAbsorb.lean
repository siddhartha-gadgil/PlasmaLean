/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTerms

/-! # Absorption of the electric drift on the actual field -/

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

namespace Energy

open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {h R A K B a b α : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

variable {N : ℝ}

def fieldLimit (e M P D T : ℝ) (par : Parameters) := D+drivenEnvelope e M P D T par

def velocityLimit (e M P D T : ℝ) (par : Parameters) (i : Fin 6) :=
  let W := fieldLimit e M P D T par
  max 1 (‖charges e i‖ * (W+W))

def bulkCost (i : Fin 6) (N R α : ℝ) :=
  (2 + 27*(‖charges e i‖ * fieldLimit e M P D T par)^2*R/α/2) * r.C^2 + 2*r.C*N

theorem bulk_pos (i : Fin 6) (q : 0 ≤ N) (p : 0 < α) (s : 0 ≤ R) :
    0 ≤ bulkCost r i N R α := by
  have o : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  unfold bulkCost
  positivity

theorem actual_drift (i : Fin 6) (c : Budget h R A K B χ u)
    (w : velocityLimit e M P D T par i ≤ A) (p : 0 < α)
    (pa : 0 < a) (pb : 0 < b) {t : ℝ} (v : t ∈ Icc 0 T) :
    let W := Change.Harmonic.weight χ u
    let U := averaged r i a b t
    let H := fun x => fderiv ℝ W x (speciesFlow r i t x) * U x^2
    Integrable H ∧ (∫ x, H x) ≤ rateIntegral r i α a b W t / 2 +
      (2 + 27*(‖charges e i‖ * fieldLimit e M P D T par)^2*R/α/2) * (K*r.C^2) := by
  obtain ⟨me,mb⟩ := signal_meas r
  have em : Measurable (fun z => signalE r (t,z)) :=
    me.comp (measurable_const.prodMk measurable_id)
  have bm : Measurable (fun z => signalB r (t,z)) :=
    mb.comp (measurable_const.prodMk measurable_id)
  have be := fun z => (signal_bound r t v z).1
  have bb := fun z => (signal_bound r t v z).2
  have f := averaged_smooth r i pa pb t
  have j := (square_drift e i em bm be bb
    ((Change.Harmonic.weight_smooth c.band c.profile.smooth).of_le (by simp))
    (weight_compact c.band _) (f.of_le (by simp))).2.1
  have hU (x : Y) : |averaged r i a b t x| ≤ r.C := by
    rw [← Real.norm_eq_abs]
    exact Translate.phase_bound r i pa pb t x
  have dr := c.costs.drift c.band c.profile c.nonneg e i em bm be bb w p f hU
  intro W U H
  exact ⟨j,(le_abs_self (∫ x, H x)).trans dr⟩

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
