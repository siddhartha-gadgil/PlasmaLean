/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegrated

/-! # The square identity for the realized smoothed density -/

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

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b : ℝ} {ψ : ℝ → ℝ} {χ : Y → ℝ}

def averagedStart (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (a b : ℝ) (x : Y) :=
  start (lineLaunch l r₀ Z) (place i (atCenter b x.2)) (atCenter a x.1)

theorem time_square (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (p : ContDiff ℝ 1 ψ) (z : ψ T = 0)
    (c : Continuous χ) (k : HasCompactSupport χ) (low : ∀ x, χ x ≠ 0 → 2*b ≤ ‖x.2‖) :
    Integrated T (squareTime (averaged r i a b) (activity r Q i α a b) ψ χ)
      (fun x => χ x * (ψ 0 * (averagedStart l r₀ Z i a b x)^2)) :=
  integrated_square (confined_average r i pa pb) (confined_activity r src i α pa pb)
    p z c k (fun x h => signal_trace r src i law pa pb x (low x h))

def squareSpace (χ U N G E : Y → ℝ) (V : Y → Y) (C : Fin 3 → Y → ℝ) (x : Y) :=
  fderiv ℝ χ x (V x)*U x^2 - 2*χ x*N x*(∑ j, (rotation j U x)^2) +
    2*χ x*U x*(G x+E x) - 2*χ x*(∑ j, rotation j U x*C j x)

def squareTerms (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b : ℝ)
    (χ : Y → ℝ) (t : ℝ) :=
  let F := speciesPhase r i t
  let k := rectangle a b
  let V := speciesFlow r i t
  let N := softRate α b
  squareSpace χ (averaged r i a b t) (fun x => N x.2)
    (sweep (slice (Q i) t) k) (driftError F k V) V (spinError F k N)

theorem Confined.slice_int {U : ℝ → Y → ℝ} (m : Confined T U) {K : Set Y}
    (k : IsCompact K) {t : ℝ} (h : t ∈ Icc 0 T) (off : ∀ x ∉ K, U t x = 0) :
    Integrable (U t) := by
  obtain ⟨B,_,u⟩ := m.bound k
  rw [← integrableOn_iff_integrable_of_support_subset
    (show Function.support (U t) ⊆ K from fun x hx => by_contra fun l => hx (off x l))]
  exact IntegrableOn.of_bound k.measure_lt_top
    m.meas.of_uncurry_left.aestronglyMeasurable B
    ((ae_restrict_mem k.measurableSet).mono (u t h))

theorem averaged_smooth (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (t : ℝ) :
    ContDiff ℝ ∞ (averaged r i a b t) :=
  sweep_smooth (species_local r i t) (rectangle_smooth _ _) (rectangle_compact pa pb)

theorem space_square (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b) (c : ContDiff ℝ 1 χ)
    (k : HasCompactSupport χ) (v : SpinFree χ) {t : ℝ} (h : t ∈ Icc 0 T) :
    let W := fun x => χ x * (2*averaged r i a b t x * activity r Q i α a b t x)
    Integrable W ∧ Integrable (squareTerms r Q i α a b χ t) ∧
      (∫ x, W x) = ∫ x, squareTerms r Q i α a b χ t x := by
  intro W
  have u := confined_average r i pa pb
  have m := confined_activity r src i α pa pb
  have j : Integrable W :=
    ((Confined.spatial c.continuous).mul (((Confined.spatial
      (continuous_const (y:=(2:ℝ)))).mul u).mul m)).slice_int k.isCompact h
        (fun x l => by simp [image_eq_zero_of_notMem_tsupport l])
  obtain ⟨me,mb⟩ := signal_meas r
  have d := softRate_smooth α b
  refine ⟨j,?_⟩
  exact square_parts e i (me.comp (measurable_const.prodMk measurable_id))
    (mb.comp (measurable_const.prodMk measurable_id))
    (fun z => (signal_bound r t h z).1) (fun z => (signal_bound r t h z).2)
    c k v (c.mul ((d.of_le (by simp)).comp contDiff_snd))
    (fun _ => softRate_radial α b) ((averaged_smooth r i pa pb t).of_le (by simp))
    (fun j => (spin_smooth (species_local r i t) (rectangle_smooth _ _)
      (rectangle_compact pa pb) (softRate_bound α pb) d j).of_le (by simp))
    (ae_of_all _ fun x _ => signal_split r i α pa pb t h (slice (Q i) t) x) j

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
