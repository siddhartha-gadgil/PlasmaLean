/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarFlattened

/-! # A cutoff-independent limit at any prescribed positive width -/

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



variable {K : ℝ}

/-- The width need not precede the magnetic amplitude or the phase cap.
The convergence statement is for each fixed positive-width test. -/
theorem Growing.transverse (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R z : ℝ) (p : 0 ≤ h) :
    ∃ B, 0 ≤ B ∧ B ≤ 2*h * (10 * Transit.cost (R+K)) ∧
      Tendsto (fun n => meteredAmount (r n) T (patch R z h) (scale n • movedPoint w.Ψ j q))
        atTop (𝓝 B) := by
  obtain ⟨G,pos,m,⟨C,cap⟩,u⟩ := ex.flattened short bd large side q (R+K)
  have c := u _ Subset.rfl (isCompact_closedBall 0 (R+K))
  have e : Transit.column T (closedBall 0 (R+K)) (outward w.Ψ j q) G ≤
      10 * Transit.cost (R+K) :=
    le_of_tendsto c (.of_forall fun n =>
      stock_ball (r n) ex.singular_rate (ex.positive n) short.2.le _ _)
  have k : 0 ≤ K := by
    obtain ⟨v,_,_,b⟩ := a
    exact (norm_nonneg v).trans b
  refine ⟨_,?_,?_,u _ (inter_subset_left.trans
    (closedBall_subset_closedBall (le_add_of_nonneg_right k))) (patch_compact R z h)⟩
  · exact integral_nonneg fun _ => integral_nonneg fun _ => pos _
  exact (Transit.column_bound a p pos m cap).trans (mul_le_mul_of_nonneg_left e (by positivity))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
