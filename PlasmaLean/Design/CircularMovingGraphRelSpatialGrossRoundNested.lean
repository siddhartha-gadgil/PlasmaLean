/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundChain

/-! # One nested pulse plan with round probes and the magnetic anchors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {X Y A O B E : Set Space} {q : Space} {R : ℝ}

def RoundCuts (q : Space) (R : ℝ) (E : Set Space) (U : ℝ → Set Space) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) R, U (volume.real (ball q r) / volume.real E) = ball q r

theorem round_nested (x : Regular X) (y : Regular Y) (a : Regular A) (o : Regular O)
    (e : Regular E) (b : Regular B) (xy : X ⊆ Y) (yb : Y ⊆ B) (ba : B ⊆ A)
    (ao : A ⊆ O) (oe : O ⊆ E) (px : 0 < volume.real X)
    (mx : volume.real X < volume.real Y) (my : volume.real Y < volume.real A)
    (ma : volume.real A < volume.real O) (mo : volume.real O < volume.real E)
    (pb : volume.real A / 2 < volume.real B)
    (pr : 0 < R) (sub : ball q R ⊆ X) (vb : volume.real (ball q R) < volume.real X) :
    ∃ U, Nested A O E B U ∧ Anchors X Y A E U ∧ RoundCuts q R E U := by
  have start := (round_chain q pr).join (sweep_chain (regular_ball q pr.le) x sub)
  have left := start.join (sweep_chain x y xy)
  have mid := (sweep_chain y b yb).join (sweep_chain b a ba)
  have right := (sweep_chain a o ao).join (sweep_chain o e oe)
  let P := fun S => (((Round q R S ∨ Cuts.Sweep (ball q R) X S) ∨ Cuts.Sweep X Y S) ∨ (Cuts.Sweep Y B S ∨ Cuts.Sweep B A S)) ∨
    (Cuts.Sweep A O S ∨ Cuts.Sweep O E S)
  have h : Chain ∅ E P := (left.join mid).join right
  have all : ∀ Z ∈ Anchored q R X Y A O E, P Z := by
    rintro Z (m|⟨r,hr,rfl⟩)
    case inr => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩)))
    simp only [mem_insert_iff,mem_singleton_iff] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.left
    · exact Or.inl (Or.inl (Or.inl start.right))
    · exact Or.inl (Or.inl left.right)
    · exact Or.inr right.left
    · exact Or.inr (Or.inl (sweep_chain a o ao).right)
    exact h.right
  have pc := (px.trans mx).trans my
  have pe := pc.trans (ma.trans mo)
  obtain ⟨U,u,mono,size,j⟩ := h.select pe all (anchor_all pr vb mx my ma mo)
  refine ⟨U,⟨pc,ma,mo,fun r hr => (h.range _ (u r hr)).2.2,mono,size,?_,
    j A (Or.inl (by simp)),j O (Or.inl (by simp)),?_,?_⟩,
    ⟨px,mx,my,j X (Or.inl (by simp)),j Y (Or.inl (by simp))⟩,
    fun r hr => j _ (Or.inr ⟨r,hr,rfl⟩)⟩
  · simpa using j ∅ (Or.inl (by simp))
  · simpa [pe.ne'] using j E (Or.inl (by simp))
  intro r hr v
  apply h.ordered (u _ hr) (show P B from
    Or.inl (Or.inr (Or.inl (sweep_chain y b yb).right)))
  exact (size _ hr).trans_lt (v.trans_lt pb)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
