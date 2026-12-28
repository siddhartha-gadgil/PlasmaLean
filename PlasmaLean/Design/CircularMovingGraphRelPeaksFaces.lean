/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksCurrent

/-! # Summing local slabRate readings on two faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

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


variable {u z t : ℝ} {A : ℝ → ℝ → ℝ}


variable {Y Y' : Fin 4 → ℝ → Space} {R' K K' : ℝ}

theorem instant_faces (he : 0 < ε) (pl : 1 ≤ Λ) (pu : 0 < u) (hu : u ≤ 1)
    (hz : |z| ≤ 1) (ht : t ∈ Icc (0:ℝ) 10)
    (l : Bands.Cover w.Ψ w.i R K Y) (l' : Bands.Cover w.Ψ w.o R' K' Y') :
    slabRate r z u t ≤ Λ * (instantFace r Y R z u t + instantFace r Y' R' z u t) := by
  have a := zero_lt_one.trans_le pl
  rw [slabRate,← integral_const_mul,← instantFace_eq,← instantFace_eq]
  refine Bands.two_faces l l' pl hz hu ?_ ?_ ?_ ?_
  · exact (measurable_const (a:=(2*u)⁻¹)).mul (observation_meas r he).of_uncurry_left
  · exact (Sections.obs_int (r:=r) he t).const_mul _
  · exact fun x => mul_nonneg (by positivity) (abs_nonneg _)
  filter_upwards [instantaneous_off r he a ht] with x hx y
  rw [hx y,mul_zero]

def instantFaceCost (A : ℝ → ℝ → ℝ) (R K : ℝ) :=
  4 * (2*π*(carrierSI * A R K / 2) + 1)

theorem instantFaceCost_pos (p : ∀ R K, 0 ≤ A R K) (R K : ℝ) : 0 < instantFaceCost A R K := by
  have f := p R K
  have a := carrierSI_pos
  unfold instantFaceCost
  positivity

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
