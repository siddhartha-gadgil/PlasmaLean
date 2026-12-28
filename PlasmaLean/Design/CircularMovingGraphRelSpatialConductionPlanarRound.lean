/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDrive

/-! # Cancellations exterior to the kinetic light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {u : Cell} {R' : Space ≃ₗᵢ[ℝ] Space}

def Round (u : Cell) := ∀ R : Space ≃ₗᵢ[ℝ] Space, Sheet.rotate R u = u

theorem round_of {F : Fin 6 → Space → ℝ}
    (slot : ∀ i, ∀ᵐ p, u (i,p) = F i p)
    (symm : ∀ i p q, ‖p‖ = ‖q‖ → F i p = F i q) : Round u := by
  intro R
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards with i
  filter_upwards [Sheet.rotate_slot R u i,slot i,R.measurePreserving.quasiMeasurePreserving.ae
    (slot i)] with p a b c
  exact a.trans (c.trans ((symm i _ _ (R.norm_map p)).trans b.symm))

theorem round_inventory {U : ℝ → Cell} {X : Pulse.Exterior.Profile}
    (w : Kato.Exterior T P U X) (t : ℝ) : Round (U t) :=
  round_of (F:=fun i p => X i (t,p)) (fun i => w.slot i t) (fun i => w.radial i t)

theorem round_seed (a : Launch l L) : Round (seedCell l) :=
  round_of (F:=fun i p => l.val (i,p)) (fun i => species_ae (seedCell_ae l) i) a.radial

theorem round_empty : Round 0 := fun R => map_zero (Sheet.rotate R)

theorem round_launch (a : Launch l L) (b : Launch r₀ L) (Z x : ℝ) :
    Round (lineLaunch l r₀ Z x) := by
  unfold lineLaunch
  split_ifs
  · exact round_seed a
  · exact round_seed b
  exact round_empty

theorem Round.invariant (a : Round u) (i : Fin 6) (R : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ p, u (i,R p) = u (i,p) := by
  filter_upwards [Sheet.rotate_slot R u i] with p h
  rwa [a R,eq_comm] at h

theorem odd_zero {f : Space → ℝ} (odd : ∀ᵐ p, f (R' p) = -f p) : (∫ p, f p) = 0 := by
  have j : (∫ p, f p) = -(∫ p, f p) := by
    rw [← integral_neg]
    exact (R'.measurePreserving.integral_comp R'.toHomeomorph.measurableEmbedding f).symm.trans
      (integral_congr_ae odd)
  linarith

theorem Round.test (a : Round u) (i : Fin 6) {f : Space → ℝ}
    (odd : ∀ p, f (R' p) = -f p) : integralTest (place i f) u = 0 := by
  rw [test_place]
  apply odd_zero (R':=R')
  filter_upwards [a.invariant i R'] with p hp
  rw [hp,odd,mul_neg]

theorem Round.reaction (a : Round u) (d : Calibrated) (b : Kinetic.Packed par C L u)
    (i : Fin 6) {f : Space → ℝ} (odd : ∀ p, f (R' p) = -f p) :
    sourceMoment d par (place i f) u = 0 := by
  rw [source_place]
  apply odd_zero (R':=R')
  filter_upwards [Sheet.raw_slot R' d b i] with p hp
  rw [a R'] at hp
  rw [← hp,odd,mul_neg]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
