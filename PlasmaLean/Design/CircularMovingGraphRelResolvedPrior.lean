/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedScan
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailEnvelope

/-! # Field estimate chosen before the momentum gate -/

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

def Prior (v : Device τ β) (e T : ℝ) (p : 0 ≤ T) (P : Parameters)
    (P₀ R N Q L : ℝ) (s : Sensors) (h : ∀ i, Measurable (rate i)) (C₀ X : ℝ) : Prop :=
  ∀ {Λ w δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}
    (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) h (δ n)),
    Tendsto Λ atTop atTop → Tendsto w atTop atTop →
    Tendsto (fun n => w n / Λ n) atTop (𝓝 0) →
    (∀ n, (k n).UnitAt (ε n)) → (∀ n, 0 < ε n) → (∀ n, ε n ≤ 1) →
    Tendsto ε atTop (𝓝 0) → (∀ n, 0 < δ n) →
    HasCells v.a s P T L Q f₀ →
    ∀ S ≤ T, (∀ t < S, ∀ᶠ n in atTop, t ≤ (r n).time) →
    ∀ t ∈ Ioo 0 S, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t,
      size (k n) (r n).pos.le (prefixHistory (r n).le (r n).u) C₀ s ≤ X

/-- The prior estimate depends on the target support Q for radial cells.
It precedes both the stop L and the outer sensor F. -/
theorem prior (u : Mollifier.Traces v) (bd : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3)
    (h : ∀ i, Measurable (rate i)) (d : 0 ≤ P.A+T*N) (e R : ℝ) :
    ∃ X ≥ 0, ∀ L > Q, ∀ F : ℝ, ∀ hi : Rel.Collision.A+7000 ≤ F,
      Prior v e T pt.le P P₀ R N Q L (Sensors.radial _ d F hi) h C₀ X := by
  obtain ⟨B,_,free⟩ := uniform_free v pt
  obtain ⟨ct,pr,sg⟩ := cube_rates pos law Q
  obtain ⟨X,pX,estimate⟩ := Tail.field_uniform masses_pos (charges e) h pq sg (stopBudget P T N)
    C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql F hi Λ w δ ε k pw pl f₀ r large broad thin unit pe ph lim small cells S st reach t short
  obtain ⟨_,_,sl⟩ := cube_rates pos law L
  obtain ⟨J,_,_,_,_,life⟩ := lifetime bd pt ql h sl P N e
  let σ := Sensors.radial _ d F hi
  let G := combined P (σ.theta v.a.p) (σ.gain v.a.p P)
  obtain ⟨η,pη,v₀⟩ := estimate L ql.le sl G J
  have high := Run.high_scan r u bd pt ql pq ct pr sl large broad thin unit pe ph lim small
    cells st reach short η pη
  filter_upwards [large.eventually free,large.eventually life,high,reach t short.2]
    with n init data bound long
  have l := data (unit n) (small n) (r n)
  have cost : Tail.Budget (r n).pulse (stopBudget P T N) C₀ Q L T J := by
    refine ⟨(r n).caps bd ql.le (unit n) (small n),le_rfl,?_,l.2⟩
    filter_upwards [(r n).prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall hq h)
  exact v₀ cost (r n).prepared.2.2 (unit n)
    (fun y hy => init (pw n) (pl n) _ _ (unit n) y (Icc_subset_Icc_right (r n).le hy))
    short.1 long bound

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
