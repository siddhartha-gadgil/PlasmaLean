/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighFlat
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetObserve
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLowPhase

/-! # Translating a bounded observation region into the comparison column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}

namespace SheetRun

def halfWidth (τ J : ℝ) (w : Space) := |J| + ‖w‖ + 2*τ + 2

theorem halfWidth_large (τ J : ℝ) (w : Space) :
    2*τ + 2 ≤ halfWidth τ J w := by
  unfold halfWidth
  linarith [abs_nonneg J,norm_nonneg w]

theorem halfWidth_covers (origin : c₀.origin = -w) (τ J : ℝ)
    (x : Space) (h : x ∈ closedBall 0 (J+τ)) :
    |c₀.axial x| + τ ≤ halfWidth τ J w := by
  have v := (PiLp.norm_apply_le (c₀.O (x - c₀.origin)) 2).trans
    ((c₀.O.norm_map _).le.trans (norm_sub_le _ _))
  rw [Real.norm_eq_abs] at v
  unfold Coordinates.axial halfWidth
  rw [origin,norm_neg] at v
  rw [origin]
  linarith [mem_closedBall_zero_iff.mp h,le_abs_self J]

theorem Bulk.high_column (bulk : Bulk r c₀ u G b z ι)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (bound : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    (mono : StrictMono ι) (short : τ ∈ Ico 0 S) (pos : 0 ≤ L) (ten : τ ≤ 10)
    {J : ℝ} (width : ∀ x ∈ closedBall (0:Space) (J+τ), |c₀.axial x|+τ ≤ Z)
    {Pcut : ℝ} (low : referenceCap e M P' D 10 P ≤ Pcut) :
    High τ L Pcut (closedBall 0 J) (fun n => (r n).time) G b z ι := by
  intro j η pη
  have cp := isCompact_closedBall (0:Space) (J+τ)
  apply bulk.high sample bound wall pt pl sg large unit pd mono short pos cp
    measurableSet_closedBall (cone_ball J τ) width j _ η pη
  filter_upwards [c₀.low_section u ten j (closedBall 0 (J+τ))] with u hu
  exact hu.mono fun _ h l => h (low.trans_lt l)

end SheetRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
