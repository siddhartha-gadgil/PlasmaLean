/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBulk
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBulk
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformDeparture

/-! # Local strong convergence with no angular compactness -/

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
variable {τ β c e T P₀ R N Q L S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {rate : ℕ → Fin 6 → ℝ → ℝ}
    {h : ∀ n i, Measurable (rate n i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) (h n) (δ n))
variable {A J r₀ C : ℝ} {b : ℕ → Space} {center : Space} {Y : Pulse.Exterior.Profile}
    {V : ℝ → Cell} {z : ℕ → ℕ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ}

/-- All six species converge in local spacetime mass. This statement
also controls cones centered in the middle of either transition layer. -/
theorem Run.drifting_bulk (u : Mollifier.Traces v)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (a : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L b s F z)
    (short : A ∈ Ico 0 S) (ref : ReferenceCell v.a s P A L Y V)
    (initial : ∀ J, 0 < J →
      Tendsto (fun n => phaseDistance (b n) 0 J (f₀ n) Y 0) atTop (𝓝 0))
    {D : Set Space} (cp : IsCompact D) (i : Fin 6) :
    Flat.Bulk A L D (Flat.diff (fun n => (r n).time) F b z Y i) := by
  obtain ⟨R,pR,hR⟩ := cp.isBounded.subset_ball_lt 0 (0:Space)
  obtain ⟨n,hn⟩ := (a.reach A short.2).exists
  have le := hn.trans (r n).le
  obtain ⟨Z,t,h⟩ := Run.drifting_cone r u large thin ref short.1 le (a.reach A short.2)
    (lt_add_one (R+A)) pR.le unit pos lim small (initial _ (by linarith [short.1]))
  refine Flat.frames_bulk a i short.2 hR (fun n t ht =>
    Sample.initial_square ((r n).pulse.evolution.box t ht)) ref
    (t.comp a.mono.tendsto_atTop) ?_
  filter_upwards [a.mono.tendsto_atTop.eventually h] with n m t ht
  exact (m t ht).1

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
