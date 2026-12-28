/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalOffset

/-! # Uniform control of a transverse column on a compact band of offsets -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}



variable {K : ℝ}

theorem Growing.shifted_inventory (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R : ℝ) (p : 0 < h) :
    ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 →
      (2*h)⁻¹ * meteredAmount (r n) T (patch R z h) (scale n • movedPoint w.Ψ j q) ≤
        2 * (10 * Transit.cost (R+K) + 1) := by
  obtain ⟨s,_,f,u⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls p
  let m n := scale n • movedPoint w.Ψ j q
  have cut : ∀ᶠ n in atTop, ∀ y ∈ s,
      meteredAmount (r n) T (patch R y (2*h)) (m n) ≤
        2*(2*h) * (10 * Transit.cost (R+K) + 1) := by
    refine (eventually_all_finite f).mpr (fun y _ => ?_)
    obtain ⟨B,_,upper,v⟩ := ex.transverse short bd large side q a R y
      (show 0 ≤ 2*h by positivity)
    exact v.eventually_le_const (upper.trans_lt
      (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)))
  filter_upwards [cut] with n b z hz
  obtain ⟨y,hy,k⟩ := mem_iUnion₂.mp (u (abs_le.mp hz))
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2*h)]
  refine (nearby_inventory (r n) (m n) (mem_ball.mp k)).trans ((b y hy).trans_eq ?_)
  ring
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
