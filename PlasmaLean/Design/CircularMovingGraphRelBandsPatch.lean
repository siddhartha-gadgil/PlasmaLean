/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsWhole

/-! # Integrating the same time density in local and global coordinates -/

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


theorem patch_integral (he : 0 < ε) (pl : 0 < Λ) (R z u : ℝ) (p : Space) :
    (∫ x in Transit.patch R z u, timeDensity r u (x+p)) = patchCharge r R z u 10 p := by
  let J := (fun x => x-p) ⁻¹' Transit.patch R z u
  have d (f : Space → ℝ) : (∫ x in Transit.patch R z u, f (x+p)) = ∫ x in J, f x := by
    have e : (fun x => x+p) ⁻¹' J = Transit.patch R z u := by ext; simp [J]
    have a := (measurePreserving_add_right volume p).setIntegral_preimage_emb
      (MeasurableEquiv.addRight p).measurableEmbedding f J
    rwa [e] at a
  rw [d (timeDensity r u),← amount_integral r he pl,patchCharge_eq]
  exact congrArg ((2*u)⁻¹ * ·) (integral_congr_ae (.of_forall fun t => (d (observation r t)).symm))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
