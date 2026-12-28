/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorPatch

/-! # Actual metered normal-current convergence over any compact patch -/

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

private theorem normal_from_errors {a b : ℕ → ℝ}
    (h : Tendsto a atTop (𝓝 0)) (d : Tendsto (fun n => |a n - b n|) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  have g := h.abs.add d
  rw [abs_zero,zero_add] at g
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ g
  intro n
  rw [Real.dist_eq,sub_zero]
  simpa only [abs_sub_comm (a n) (b n),sub_zero,add_comm] using
    abs_sub_le (b n) (a n) 0

/-- Strong local normal current convergence in space and time for the inner interface.
This uses the actual metered release, with no further selection. -/
theorem Growing.inner_normal_gap (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.i q⟫| + T ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x (chargeUnit ε)) (plasmaSeed y (chargeUnit ε))) :
    Tendsto (fun n => meteredGap (r n) T J (scale n • movedPoint w.Ψ w.i q)
      (outward w.Ψ w.i q) (outward w.Ψ w.i q) (normalSlot u)) atTop (𝓝 0) := by
  obtain ⟨me,bd⟩ := normalSlot_regular u
  obtain ⟨k,δ,seq,b,lim⟩ := ex.gap_diagonal compact (movedPoint w.Ψ w.i q)
    (outward w.Ψ w.i q) (outward w.Ψ w.i q) me bd short.2.le
  exact normal_from_errors (b.inner_normal_gap short short.2.le length compact wide u) lim

/-- Strong local normal current convergence in space and time for the outer interface.
This uses the actual metered release, with no further selection. -/
theorem Growing.outer_normal_gap (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.o q⟫| + T ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y (chargeUnit ε)) (vacuumSeed (charges (chargeUnit ε)))) :
    Tendsto (fun n => meteredGap (r n) T J (scale n • movedPoint w.Ψ w.o q)
      (outward w.Ψ w.o q) (outward w.Ψ w.o q) (normalSlot u)) atTop (𝓝 0) := by
  obtain ⟨me,bd⟩ := normalSlot_regular u
  obtain ⟨k,δ,seq,b,lim⟩ := ex.gap_diagonal compact (movedPoint w.Ψ w.o q)
    (outward w.Ψ w.o q) (outward w.Ψ w.o q) me bd short.2.le
  exact normal_from_errors (b.outer_normal_gap short short.2.le length compact wide u) lim

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
