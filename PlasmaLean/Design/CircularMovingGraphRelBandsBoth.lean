/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsPatch

/-! # A whole-slab estimate from local observations on the two measured sheets -/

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


def faceAverage (Y : Fin 4 → ℝ → Space) (R z u : ℝ) :=
  ∑ i, ∫ v in Bands.window, patchCharge r R z u 10 (Λ • Y i v)

theorem face_eq (he : 0 < ε) (pl : 0 < Λ) (Y : Fin 4 → ℝ → Space) (R z u : ℝ) :
    Bands.mean Y R Λ z u (timeDensity r u) = faceAverage r Y R z u := by
  simp only [Bands.mean,faceAverage,patch_integral r he pl]

variable {Y Y' : Fin 4 → ℝ → Space} {R' K K' z u : ℝ}

theorem full_slab (he : 0 < ε) (pl : 1 ≤ Λ) (pu : 0 < u) (hu : u ≤ 1)
    (hz : |z| ≤ 1)
    (l : Bands.Cover w.Ψ w.i R K Y) (l' : Bands.Cover w.Ψ w.o R' K' Y') :
    (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in Bands.strip z u, observation r t x) ≤
      Λ * (faceAverage r Y R z u + faceAverage r Y' R' z u) := by
  have a := zero_lt_one.trans_le pl
  rw [amount_integral r he a,← face_eq r he a,← face_eq r he a]
  exact Bands.two_faces l l' pl hz hu (timeDensity_meas r he a u)
    (timeDensity_int r he a u) (timeDensity_pos r pu) (.of_forall (timeDensity_off r a u))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
