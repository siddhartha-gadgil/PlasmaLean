/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsSingle

/-! # Uniform counts for every fixed positive width -/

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

/-- A coefficient independent of magnetic amplitude, momentum cutoff,
angular diffusion strength and detector width. -/
def snapshotCost (R K : ℝ) := 12 * Transit.cost (R+1+K) + 2

theorem snapshotCost_pos (R K : ℝ) : 0 < snapshotCost R K := by
  have p := cost_nonneg (R+1+K)
  unfold snapshotCost
  positivity

/-- The width is fixed before taking the scale large. At that width the
offset and observation time may vary together, even with the run. -/
theorem Growing.snapshots (ex : Growing r α M P)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R : ℝ) (p : 0 < h) :
    ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      (∫ x in Transit.patch R z h, carriers ((r n).cells t (x+scale n • movedPoint w.Ψ j q)))
        ≤ h * snapshotCost R K := by
  obtain ⟨s,_,f,u⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls p
  let m n := scale n • movedPoint w.Ψ j q
  have cut : ∀ᶠ n in atTop, ∀ y ∈ s, ∀ t ∈ Icc (0:ℝ) 10,
      snapshot (r n) (m n) (Transit.patch R y (2*h)) t ≤
        3*(2*(2*h))*Transit.cost (R+1+K) + 2*h :=
    (eventually_all_finite f).mpr (fun y _ =>
      ex.single_snapshot bd large side q a R y (by positivity))
  filter_upwards [cut] with n b z hz t ht
  obtain ⟨y,hy,k⟩ := mem_iUnion₂.mp (u (abs_le.mp hz))
  have dis := mem_ball.mp k
  have sub : Transit.patch R z h ⊆ Transit.patch R y (2*h) := by
    rintro x ⟨i,e⟩
    change |x 1-z| ≤ h at e
    rw [Real.dist_eq] at dis
    exact ⟨i,(abs_sub_le (x 1) z y).trans (show |x 1-z| + |z-y| ≤ 2*h by linarith)⟩
  refine le_trans ?_ ((b y hy t ht).trans_eq ?_)
  · exact setIntegral_mono_set ((count_int (r n) t).comp_add_right (m n)).restrict
      (ae_of_all _ fun _ => count_pos _ _ _) (ae_of_all _ (fun _ => @sub _))
  unfold snapshotCost
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
