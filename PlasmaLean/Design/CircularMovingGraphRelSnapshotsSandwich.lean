/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsChange

/-! # Comparison between sharp and smooth detectors -/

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
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open GraphMetric.Cuts


variable {A z t t' : ℝ} {ψ : Space → ℝ}

theorem detector_sandwich (p : Space) (b : SmoothDetector R z h A ψ) (t : ℝ) :
    snapshot r p (Transit.patch R z h) t ≤ detector r p ψ t ∧
    detector r p ψ t ≤ snapshot r p (Transit.patch (R+1) z (2*h)) t := by
  let f x := carriers (r.cells t (x+p))
  have e : detector r p ψ t = ∫ x, ψ x * f x := by
    rw [detector,← integral_add_right_eq_self _ p]
    simp only [add_sub_cancel_right,f]
  have a : Integrable f := (count_int r t).comp_add_right p
  have n (x) : 0 ≤ f x := count_pos ..
  have j : Integrable (fun x => ψ x * f x) := by
    refine a.mono' (b.smooth.continuous.aestronglyMeasurable.mul a.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (b.range _).1 (n _))]
    exact mul_le_of_le_one_left (n x) (b.range x).2
  rw [e,snapshot,snapshot,← integral_indicator (patch_meas ..),
    ← integral_indicator (patch_meas ..)]
  constructor
  · refine integral_mono (a.indicator (patch_meas ..)) j ?_
    intro x
    dsimp only
    by_cases c : x ∈ Transit.patch R z h
    · rw [indicator_of_mem c,b.inner x c,one_mul]
    rw [indicator_of_notMem c]
    exact mul_nonneg (b.range _).1 (n _)
  refine integral_mono j (a.indicator (patch_meas ..)) ?_
  intro x
  dsimp only
  by_cases c : x ∈ Transit.patch (R+1) z (2*h)
  · rw [indicator_of_mem c]
    exact mul_le_of_le_one_left (n x) (b.range _).2
  have l : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun q => c (b.outer q))
  rw [l,zero_mul,indicator_of_notMem c]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
