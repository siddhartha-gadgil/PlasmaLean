/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConfinedRate

/-! # Space and time control for a realized planar solution -/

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

open Average Fields.QSRank

theorem confined_phase (i : Fin 6) : Confined T (speciesPhase r i) :=
  Confined.of_bound (M:=r.C) (species_meas r i) fun t _ => species_bound r i t

theorem confined_flow (i : Fin 6) : Confined T (speciesFlow r i) := by
  have f : Measurable (fun x : ℝ × Y => (x.1,x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have a := (V_smooth (masses_pos i)).continuous
  have j := (show Continuous (fun u : Space × Space => cross u.1 u.2) from
    (crossBilinear.continuous.comp continuous_fst).clm_apply continuous_snd).measurable
  obtain ⟨m,n⟩ := signal_meas r
  have M := (((PiLp.continuous_apply 2 _ 2).comp a).measurable.comp measurable_snd.snd).prodMk
    ((measurable_const (a:=charges e i)).smul ((m.comp f).add (j.comp
      ((a.measurable.comp measurable_snd.snd).prodMk (n.comp f)))))
  exact Confined.of_bound M fun t h => velocity_bound e i
    (fun z => (signal_bound r t h z).1) (fun z => (signal_bound r t h z).2)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {a b : ℝ}

theorem confined_source (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) : Confined T (slice (Q i)) := by
  obtain ⟨U,_,h⟩ := src.bound
  exact Confined.of_bound (M:=U) (slice_meas (src.meas i)) fun _ _ _ => h i _ _

def averaged (i : Fin 6) (a b t : ℝ) :=
  sweep (speciesPhase r i t) (rectangle a b)

def activity (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b t : ℝ) :=
  changeRate (rectangle a b) (softRate α b) (speciesPhase r i t) (slice (Q i) t)
    (speciesFlow r i t)

theorem confined_average (i : Fin 6) (pa : 0 < a) (pb : 0 < b) :
    Confined T (averaged r i a b) :=
  (confined_phase r i).smooth (rectangle_smooth _ _).continuous (rectangle_compact pa pb)

theorem confined_activity (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b) :
    Confined T (activity r Q i α a b) :=
  (confined_phase r i).rate (rectangle_smooth _ _) (rectangle_compact pa pb)
    (species_local r i) (softRate_bound α pb) (softRate_smooth _ _).continuous
    (confined_flow r i) (confined_source r src i)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
