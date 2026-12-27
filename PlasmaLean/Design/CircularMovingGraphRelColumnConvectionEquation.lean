/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionSlice

/-! # The complete smoothed transport equation on an annulus -/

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

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

variable {a b : ℝ}

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {N : Space → ℝ} {x : Y}

/-- The angular coefficient in this formula may be modified arbitrarily
inside the omitted core as long as it remains measurable and bounded. -/
def changeRate (k : Y → ℝ) (N : Space → ℝ) (F G : Y → ℝ) (V : Y → Y) (x : Y) :=
  angular (sweep (weightedPhase N F) k) x - convection F k V x + sweep G k x

theorem smoothed_drift (c : Kinetic.PhaseBox C g) (pa : 0 < a) (pb : 0 < b)
    (l : 2*b ≤ ‖x.2‖) (i : Fin 6) (eq : ∀ q, b ≤ ‖q‖ → N q = ν i q)
    (h : Line.Bounded N) (src : SourceRep T L d P g Q)
    (w : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Limited (lineField e E B i t)) :
    sectionMean (drift e L d P ν E B g (place i (atCenter b x.2)) (atCenter a x.1)) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t =>
      changeRate (rectangle a b) N (slice (density L g i) t) (slice (Q i) t)
        (lineField e E B i t) x := by
  filter_upwards [Measure.ae_ae_of_ae_prod src.eq,w] with t r v
  have m := density_local c i L t
  have q := rectangle_compact pa pb
  have k := rectangle_smooth a b
  obtain ⟨ig,ag⟩ := angular_sweep (weighted_local h m) k q x
  have ia := flowPair_int m (k.of_le (by simp)) q v x
  have iq := sweep_int (src.local_pair i t) k.continuous q x
  let J (y : Y) := angularPair (slice (density L g i) t) (rectangle a b) N x y -
    flowPair (slice (density L g i) t) (rectangle a b) (lineField e E B i t) x y
  let W (y : Y) := slice (Q i) t y * rectangle a b (x-y)
  have u : Integrable J ((volume : Measure ℝ).prod volume) := ig.sub ia
  have m' : Integrable W ((volume : Measure ℝ).prod volume) := iq
  rw [changeRate,ag,convection,sweep,← integral_sub ig ia]
  change _ = (∫ y, J y ∂(volume : Measure ℝ).prod volume) +
    ∫ y, W y ∂(volume : Measure ℝ).prod volume
  rw [integral_prod _ u,integral_prod _ m',← integral_add u.integral_prod_left m'.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [r,u.prod_right_ae] with z hz j
  rw [split_slice c pb l t z i eq (hz i) j]
  congr 1
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  simp only [W,slice,rectangle,Prod.fst_sub,Prod.snd_sub,atCenter]
  ring


theorem smoothed_equation (p : 0 ≤ T) (w : Kinetic.Tested T e L d P ν E B u₀ g)
    (hb : Kinetic.Bounds T C L P u₀ g)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖E z‖ ≤ D ∧ ‖B z‖ ≤ D)
    (rate : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i))
    (pa : 0 < a) (pb : 0 < b) (x : Y) (i : Fin 6)
    (l : 2*b ≤ ‖x.2‖) (eq : ∀ q, b ≤ ‖q‖ → N q = ν i q)
    (h : Line.Bounded N) (src : SourceRep T L d P g Q)
    (v : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Limited (lineField e E B i t)) :
    Trace T (start u₀ (place i (atCenter b x.2)) (atCenter a x.1))
      (fun t => sweep (slice (density L g i) t) (rectangle a b) x)
      (fun t => changeRate (rectangle a b) N (slice (density L g i) t) (slice (Q i) t)
        (lineField e E B i t) x) :=
  (local_trace p w hb bd rate pa pb x i).congr EventuallyEq.rfl
    (smoothed_drift hb.phase pa pb l i eq h src v)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
