/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltWholeField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSplitField

/-! # A common stopping budget for all nonnegative angular strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail
variable {A : ℝ}

theorem common_all (supply : Tilt.Supplies) (bd : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (d : 0 ≤ P.A+T*N) (e R : ℝ) :
    UniformBudget v e T pt.le P P₀ R N Q d (fun α => ∀ i, 0 ≤ α i) C₀ := by
  obtain ⟨B,_,free⟩ := uniform_free v pt
  obtain ⟨X,pX,estimate⟩ := Tail.field_all supply masses_pos (charges e) pq
    (stopBudget P T N) C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql F hi
  obtain ⟨J,pJ,initial⟩ := Pulse.Retarded.field_all supply masses_pos (charges e) L
    (stopBudget P T N) C₀ T (P.loss+shift P) B
  let s := Sensors.radial _ d F hi
  let G := combined P (s.theta v.a.p) (s.gain v.a.p P)
  obtain ⟨η,pη,v₀⟩ := estimate L ql.le G J
  choose! r₀ pr₀ a using fun (α : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ α i) => initial ha
  choose! r₁ pr₁ b using fun (α : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ α i) => v₀ ha
  refine ⟨fun α => min (r₀ α) (r₁ α),fun α ha => lt_min (pr₀ α ha) (pr₁ α ha),J,
    min T ((L-Q)/(1+‖charges e‖*J)),η,
    lt_min pt (div_pos (sub_pos.mpr ql) (by positivity)),pη,?_⟩
  filter_upwards [free] with Λ init
  intro α ha w pw pl f₀ δ ε k unit pd fine r
  have l := a α ha rfl (cube_meas α) (le_min_iff.mp fine).1 (r.caps bd ql.le unit pd)
    r.prepared.2.2 unit (fun t ht => init pw pl _ _ unit t (Icc_subset_Icc_right r.le ht))
  refine ⟨stop_lower r.stop l,l,?_⟩
  have cost : Tail.Budget r.pulse (stopBudget P T N) C₀ Q L T J := by
    refine ⟨r.caps bd ql.le unit pd,le_rfl,?_,l⟩
    filter_upwards [r.prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall hq h)
  intro t pn le
  exact b α ha rfl (cube_meas α) (le_min_iff.mp fine).2 cost r.prepared.2.2 unit
    (fun y hy => init pw pl _ _ unit y (Icc_subset_Icc_right r.le hy)) pn le

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
