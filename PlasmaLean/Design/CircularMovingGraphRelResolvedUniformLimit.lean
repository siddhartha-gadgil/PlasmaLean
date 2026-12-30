/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHigh
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformStrong
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformLateral

/-! # No high momenta on cones in homogeneous limits with varying scattering -/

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

open SheetRun Pulse.Discrepancy.Rays

theorem Run.drifting_limit (u : Mollifier.Traces v)
    {W : ℝ} (bound : Run.Bounded r W) (broad : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (a : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L b s F z)
    (short : A ∈ Ico 0 S) (st : S ≤ T) (pl : 0 ≤ L)
    (ref : ReferenceCell v.a s P T L Y V)
    (off : ∀ i t, t ∈ Icc 0 T → ∀ p, Q < ‖p‖ → Y i (t,p) = 0)
    (initial : ∀ J, 0 < J → Tendsto (fun n =>
      phaseDistance (b n) 0 J (f₀ n) Y 0) atTop (𝓝 0))
    (J : ℝ) :
    High A L Q (closedBall 0 J) (fun n => (r n).time) F b z id := by
  have at' := short.2.le.trans st
  have cp := isCompact_closedBall (0:Space) (J+A)
  have cv := Run.drifting_bulk r u broad thin unit pos lim small a short (cell_prefix ref at') initial cp
  intro j
  apply Run.drifting_high r bound small a short pl cp
    measurableSet_closedBall (cone_ball J A) (cell_prefix ref at') j (cv j)
  filter_upwards [ae_restrict_mem (section_meas A cp.measurableSet)] with y hy
  filter_upwards with p
  exact off j _ ⟨hy.1.1.le,hy.1.2.le.trans at'⟩ p

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
