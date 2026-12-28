/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalUniform

/-! # Monotonicity of carrier stock under an offset change -/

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
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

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


theorem nearby_inventory (p : Space) {z y : ℝ} (b : dist z y < h) :
    meteredAmount r T (Transit.patch R z h) p ≤ meteredAmount r T (Transit.patch R y (2*h)) p := by
  have c : Transit.patch R z h ⊆ Transit.patch R y (2*h) := by
    rintro x ⟨u,v⟩
    refine ⟨u,?_⟩
    change |x 1-z| ≤ h at v
    change |x 1-y| ≤ _
    rw [Real.dist_eq] at b
    exact (abs_sub_le (x 1) z y).trans (by linarith)
  refine integral_mono (count_local r T (patch_compact _ _ _) _)
    (count_local r T (patch_compact _ _ _) _) ?_
  intro t
  exact setIntegral_mono_set ((count_int r t).comp_add_right p).restrict
    (ae_of_all _ fun _ => count_pos r _ _) (ae_of_all _ (fun _ => @c _))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
