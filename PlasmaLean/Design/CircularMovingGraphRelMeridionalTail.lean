/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalCharge

/-! # The time left at the end of the measured pulse -/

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


theorem passage_interval (he : 0 < ε) (R z : ℝ) {u : ℝ} (p : Space) (pu : 0 < u)
    (a b : ℝ) (le : a ≤ b) :
    (∫ t in Ioc a b, patchRate r R z u p t) ≤ (b-a)*rateBound ε par N L R := by
  have m := integral_mono (rate_int r he R z p pu a b)
    (integrable_const (rateBound ε par N L R)) fun t => (rate_range r he R z p t pu).2
  rwa [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr le),smul_eq_mul] at m

theorem passage_tail (he : 0 < ε) (R z : ℝ) {u : ℝ} (p : Space) (pu : 0 < u)
    (short : T ∈ Ioo (0:ℝ) 10) :
    patchCharge r R z u 10 p ≤ patchCharge r R z u T p +
      (10-T)*rateBound ε par N L R := by
  unfold patchCharge
  rw [← Ioc_union_Ioc_eq_Ioc short.1.le short.2.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (rate_int r he R z p pu _ _) (rate_int r he R z p pu _ _)]
  exact add_le_add le_rfl (passage_interval r he R z p pu _ _ short.2.le)
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
