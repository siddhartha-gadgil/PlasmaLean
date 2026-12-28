/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsDuration

/-! # Tangential packing controls every fixed interior time interval -/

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

/-- The two prefix limits need not have been constructed with the same
planar realization. Each is separately invariant under the same translations. -/
theorem Growing.duration (ex : Growing r α M P) (p₁ : 0 < a₁) (l : a₁ ≤ a₂) (p₂ : a₂ < 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R z : ℝ) (p : 0 < h) :
    ∃ B, B ≤ 3*h * ((a₂-a₁)*Transit.cost (R+K)) ∧
      Tendsto (fun n => ∫ t in Ioc a₁ a₂,
        snapshot (r n) (scale n • movedPoint w.Ψ j q) (Transit.patch R z h) t)
          atTop (𝓝 B) := by
  obtain ⟨u,perp,hu,b⟩ := a
  let c n := scale n • movedPoint w.Ψ j q
  let v := outward w.Ψ j q
  let S := R+K
  obtain ⟨G,_,_,_,g⟩ := ex.flattened ⟨p₁,l.trans_lt p₂⟩ bd large side q S
  obtain ⟨F,_,_,_,f⟩ := ex.flattened ⟨p₁.trans_le l,p₂⟩ bd large side q S
  let J := Transit.patch R z h
  let B := Transit.column a₂ J v F - Transit.column a₁ J v G
  have all (Y : Set Space) (sub : Y ⊆ closedBall 0 S) (k : IsCompact Y) :
      Tendsto (fun n => ∫ t in Ioc a₁ a₂, snapshot (r n) (c n) Y t) atTop
        (𝓝 (Transit.column a₂ Y v F - Transit.column a₁ Y v G)) := by
    simp only [snapshot_interval _ l p₁.le _ k]
    exact (f Y sub k).sub (g Y sub k)
  have pk := (norm_nonneg _).trans b
  refine ⟨B,?_,all _ (inter_subset_left.trans
    (closedBall_subset_closedBall (le_add_of_nonneg_right pk))) (patch_compact R z h)⟩
  obtain ⟨m,s,many,h₁,sep⟩ := packing hu b p R z
  let Y i := carried R z h u (s i)
  have sub (i) : Y i ⊆ closedBall 0 S := fun x hx =>
    (support_shift hu b (h₁ i) (show x + s i • u ∈ Transit.patch R z h from hx)).1
  have k (i) : IsCompact (Y i) := carried_compact ..
  refine packed_duration (f:=fun n i => ∫ t in Ioc a₁ a₂, snapshot (r n) (c n) (Y i) t)
    p many ?_ (fun n => sum_duration (r n) ex.singular_rate (ex.positive n) _
      p₁.le l p₂.le Y k sub sep) (mul_nonneg (sub_nonneg.mpr l) (cost_nonneg _))
  intro i
  have r₀ := all (Y i) (sub i) (k i)
  unfold Y v at r₀
  rw [carried_column perp,carried_column perp] at r₀
  exact r₀

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
