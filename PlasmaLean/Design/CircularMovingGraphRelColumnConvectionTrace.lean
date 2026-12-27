/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionFields
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionRate
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionError

/-! # The time trace for each smoothed species of the planar solution -/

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

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b : ℝ}

/-- Time and phase variables are kept separate to allow using a time
trace for each spatial center without a common exceptional set. -/
def speciesPhase (i : Fin 6) (t : ℝ) := slice (density L (linePhase r.b r.g) i) t

def speciesFlow (i : Fin 6) (t : ℝ) := lineField e (signalE r) (signalB r) i t

theorem species_local (i : Fin 6) (t : ℝ) : LocallyIntegrable (speciesPhase r i t) volume :=
  density_local r.solution.bounds.phase i L t

theorem signal_trace (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α / s^3)
    (pa : 0 < a) (pb : 0 < b) (x : Y) (low : 2*b ≤ ‖x.2‖) :
    Trace T (start (lineLaunch l r₀ Z) (place i (atCenter b x.2)) (atCenter a x.1))
      (fun t => sweep (speciesPhase r i t) (rectangle a b) x)
      (fun t => changeRate (rectangle a b) (softRate α b)
        (speciesPhase r i t) (slice (Q i) t) (speciesFlow r i t) x) := by
  refine smoothed_equation (D:=D+drivenEnvelope e M P D T par) r.pt.le
    (signal_tested r) r.solution.bounds ?_ r.sing pa pb x i low ?_
    (softRate_bound α pb) src ?_
  · filter_upwards [Line.slab_interior T] with z hz
    exact signal_bound r z.1 (Ioo_subset_Icc_self hz) z.2
  · intro q h
    rw [softRate_eq α pb h,law _ (pb.trans_le h)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact signal_limited r i t (Ioc_subset_Icc_self ht)

theorem signal_error (i : Fin 6) (pa : 0 < a) (pb : 0 < b)
    (t : ℝ) (h : t ∈ Icc 0 T) (x : Y) :
    let F := speciesPhase r i t
    let V := speciesFlow r i t
    let k := rectangle a b
    fderiv ℝ (sweep F k) x (V x) - convection F k V x = driftError F k V x := by
  obtain ⟨m,n⟩ := signal_meas r
  obtain ⟨u,v⟩ := commutator_zero ((rectangle_smooth a b).of_le (by simp))
    (rectangle_compact pa pb) e i (m.comp (measurable_const.prodMk measurable_id))
    (n.comp (measurable_const.prodMk measurable_id))
    (fun z => (signal_bound r t h z).1) (fun z => (signal_bound r t h z).2) x
  exact commute_flow (species_local r i t) (rectangle_smooth _ _) (rectangle_compact pa pb)
    (signal_limited r i t h) x u v

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
