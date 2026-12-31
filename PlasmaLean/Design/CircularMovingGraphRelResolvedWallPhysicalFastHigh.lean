/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLocal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformPolar

/-! # From a phase tail to small traces on every translated cone -/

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
open SheetRun
open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)

variable {τ β e T P₀ R N Q L S A : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ}

variable (r : ∀ n, Run v pw pl e T p P P₀ R N Q L s f₀ (k n)
    (cube_meas (α n)) (δ n))

open WallPhysical.Fast

/-- Small momentum tails imply small lateral traces on the full observation ball,
with no flat-cell hypothesis and no spatial dilation limit. -/
theorem Run.rapid_high {W : ℝ} (bound : Run.Bounded r W)
    (pd : ∀ n, 0 < δ n) (pq : 1 ≤ Q) (pl' : 0 ≤ L)
    {s' : Sensors} {c : ℕ → Space} {z : ℕ → ℕ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (a : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L c s' F z)
    (short : A ∈ Ico 0 S)
    (b : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r n).time,
      ‖MomentumCut.tail 0 (Q+1) ((r n).f t)‖ ≤ η) :
    High A L (Q+2) (ball 0 3) (fun n => (r n).time) F c z id := by
  let X := closedBall (0:Space) (3+A)
  have k : IsCompact X := isCompact_closedBall ..
  have cover (x : Space) (hx : x ∈ ball 0 3) : closedBall x A ⊆ X := by
    intro y hy
    exact (dist_triangle y x 0).trans ((add_le_add (mem_closedBall.mp hy)
      (mem_ball.mp hx).le).trans_eq (add_comm ..))
  let d := Uniform.translated 0
  have cd : Continuous d.axial := by unfold Column.Sheet.Coordinates.axial; fun_prop
  obtain ⟨M,u⟩ := k.exists_bound_of_continuousOn cd.continuousOn
  have hz : ∀ x ∈ ball (0:Space) 3, |d.axial x| + A ≤ M+A :=
    fun x hx => add_le_add (u x (cover x hx (mem_closedBall_self short.1))) le_rfl
  let Y := fun n i => aligned (fun n => (r n).time) F c z i n
  have v : ∀ᶠ n in atTop, Uniform.Observed (charges e) masses masses_pos
      (cube_meas (α (z n))) ((‖Transport.electric‖+‖Transport.magnetic‖)*W)
      A (P.loss+shift P) P.A N X (Y n) := by
    filter_upwards [a.mono.tendsto_atTop.eventually (bound.and (a.reach A short.2))] with n hn
    exact Uniform.observed_during (Y:=fun j => F j (z n))
      (r (z n)).pulse (pd _) short.1 hn.2 (c _) hn.1 (fun j => a.represents j _)
  intro i
  exact Uniform.shell_high d (Y:=Y) (h:=fun n => cube_meas (α (z n))) i pl' short.1
    (shell_smooth Q) (fun _ => Real.smoothTransition.nonneg _)
    (fun _ _ e => by unfold WallPhysical.Fast.shell; rw [e])
    (shell_active (zero_le_one.trans pq)) k measurableSet_ball cover hz (abs_nonneg _)
    v (a.joint i) (frame_box a short.2.le Q X i) (frame_limit a short k b i)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
