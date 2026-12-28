/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighCone
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatCases

/-! # Momentum support of the flat limiting plasma and vacuum -/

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

namespace FlatRun
open SheetRun

variable {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {Q₀ : MaxwellGroup.Fiber} {H₀ : Space}

theorem target_ref (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (s₀ : Settings s P M P' L c) (cx : (inventory x).Cover M P')
    (cy : (inventory y).Cover M P') (length : τ ≤ 10) (I O : Set Space) :
    ∃ Z : ℝ → Cell, ReferenceCell a s P τ L (FlatRun.target (inventory x) (inventory y) I O) Z := by
  unfold FlatRun.target
  split_ifs
  · exact ⟨_,s₀.ref cx length⟩
  · exact ⟨_,s₀.ref cy length⟩
  · exact ⟨_,ReferenceCell.vacuum (n := 0) (r 0)⟩

theorem target_off (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (length : τ ≤ 10) (I O : Set Space) {X : Set Space} (m : MeasurableSet X)
    (L : ℝ) (j : Fin 6) {A : ℝ} (low : P' ≤ A) :
    ∀ᵐ u ∂Rays.region τ X, ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      A < ‖p‖ → FlatRun.target (inventory x) (inventory y) I O j (u.fst,p) = 0 := by
  filter_upwards [ae_restrict_mem (section_meas τ m)] with u hu
  have d : u.fst ∈ Icc 0 10 := ⟨hu.1.1.le,hu.1.2.le.trans length⟩
  filter_upwards with p hp
  have off : p ∉ closedBall (0:Space) P' :=
    fun h => hp.not_ge ((mem_closedBall_zero_iff.mp h).trans low)
  unfold FlatRun.target
  split_ifs
  · exact cx.support _ d (j,p) off
  · exact cy.support _ d (j,p) off
  · rfl

theorem Converges.high (cv : Converges r b z G
      (FlatRun.target (inventory x) (inventory y) I O) Q₀ H₀ τ)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P G z g)
    (short : τ ∈ Ico 0 S) (pos : 0 ≤ L) (s₀ : Settings s P M P' L c)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P') (length : τ ≤ 10)
    {H : ℝ} (low : P' ≤ H) (J : ℝ) :
    High τ L H (closedBall 0 J) (fun n => (r n).time) G b z id := by
  obtain ⟨Y,ref⟩ := target_ref r s₀ cx cy length I O
  have cp := isCompact_closedBall (0:Space) (J+τ)
  intro j η pη
  exact StoppedRun.flat_high r bd wall pt ql sg large unit pd w short pos cp
    measurableSet_closedBall (cone_ball J τ) ref j (cv.phase _ cp j)
    (target_off cx cy length I O cp.measurableSet L j low) η pη

end FlatRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
