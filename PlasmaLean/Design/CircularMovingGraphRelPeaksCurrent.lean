/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsGlobal
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpLocal
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsUniform

/-! # From local inventory to instantaneous absolute current -/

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

/-- A reading averaged only over the transverse spatial coordinate. -/
def slabRate (z u t : ℝ) :=
  (2*u)⁻¹ * ∫ x in Bands.strip z u, observation r t x

def instantFace (Y : Fin 4 → ℝ → Space) (R z u t : ℝ) :=
  ∑ i, ∫ v in Bands.window, patchRate r R z u (Λ • Y i v) t

theorem from_stock {y : Space} {D : ℝ} (pu : 0 < u)
    (small : (∫ x in Transit.patch R z u, carriers (r.cells t (x+y))) ≤ u * D) :
    patchRate r R z u y t ≤ carrierSI * D / 2 := by
  rw [patchRate,inv_mul_le_iff₀ (by positivity : 0 < 2*u)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left small carrierSI_pos.le).trans_eq ?_)
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (((count_int r t).comp_add_right y).restrict.const_mul _)
      (ae_of_all _ fun x => observation_bound r t (x+y))
  ring

theorem instantaneous_off (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ x, x ∉ sheetBand w.Ψ w.i Λ 13 ∪ sheetBand w.Ψ w.o Λ 13 → observation r t x = 0 := by
  filter_upwards [sheet_reading r he ht] with x eq o
  have m : x ∉ collar w.v Λ 13 := fun a => o (collar_in_bands w pl 13 a)
  rw [← eq,sheetReading,indicator_of_notMem m]

theorem instantFace_eq (Y : Fin 4 → ℝ → Space) (R z u t : ℝ) :
    Bands.mean Y R Λ z u (fun x => (2*u)⁻¹ * observation r t x) = instantFace r Y R z u t := by
  simp only [Bands.mean,instantFace,patchRate,integral_const_mul]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
