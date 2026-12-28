/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsInterior

/-! # Uniform fixed-width instantaneous inventory at one offset -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


variable {K a₁ a₂ : ℝ}


theorem Growing.single_snapshot (ex : Growing r α M P)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R z : ℝ) (p : 0 < h) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10,
      snapshot (r n) (scale n • movedPoint w.Ψ j q) (Transit.patch R z h) t ≤
        3*(2*h)*Transit.cost (R+1+K) + h := by
  obtain ⟨A,ψ,d⟩ := smooth_detector R z p
  let c n := scale n • movedPoint w.Ψ j q
  let Y := Transit.patch (R+1) z (2*h)
  have a₀ := mul_nonneg d.nonneg (cost_nonneg (R+1))
  refine instant_of_intervals (g:=fun n => snapshot (r n) (c n) Y) a₀ p ?_ ?_ ?_
  · intro n t ht s hs
    have i := (detector_sandwich (r n) (c n) d t).1
    have o := (detector_sandwich (r n) (c n) d s).2
    have w := (le_abs_self _).trans (detector_change (r n) ex.singular_rate
      (ex.positive n) (c n) d ht hs)
    exact i.trans ((sub_le_iff_le_add'.mp w).trans (add_le_add o le_rfl))
  · intro n a b pa l _
    exact snapshot_int _ l.le pa.le _ (patch_compact ..)
  intro s t ps l pt
  obtain ⟨B,m,u⟩ := ex.duration ps l.le pt bd large side q a (R+1) z
    (show 0 < 2*h by positivity)
  exact ⟨B,m.trans_eq (by ring),u⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
