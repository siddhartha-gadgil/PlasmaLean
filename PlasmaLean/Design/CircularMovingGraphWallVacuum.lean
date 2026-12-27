/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVacuumProject
public import PlasmaLean.Design.CircularMovingGraphWallFrozenLocal

/-! # Minimum energy at fixed closed-test moments in a bounded wall domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

variable {D : Set Space} {w : (Space → Space) → ℝ} {B : Space → Space}

def Solves (D : Set Space) (w : (Space → Space) → ℝ) (B : Space → Space) :=
  MemLp B 2 (volume.restrict D) ∧
  ∀ A, ClosedTest (closure D) A → (∫ x in D, ⟪B x,A x⟫) = w A

def Least (D : Set Space) (w : (Space → Space) → ℝ) (v : ShellL2 D) :=
  Solves D w v ∧ ∀ Y, Solves D w Y → Load.energy D v ≤ Load.energy D Y

theorem Solves.minimum (h : Solves D w B) (cp : IsCompact (closure D)) :
    let v := project D (h.1.toLp B)
    Least D w v ∧ (∀ z : ShellL2 D, Invisible D z → ⟪v,z⟫ = 0) ∧
    ∀ Y, Solves D w Y →
      Load.energy D Y = Load.energy D v + Load.energy D (Y-v) ∧
      (Load.energy D Y = Load.energy D v ↔ Y =ᵐ[volume.restrict D] v) := by
  intro v
  have s (Y) (y : Solves D w Y) := energy_project y.1 cp h.1 (M := v) rfl
    (fun A c => (y.2 A c).trans (h.2 A c).symm)
  exact ⟨⟨⟨Lp.memLp v,fun A c => (project_same cp h.1 A c).trans (h.2 A c)⟩,
    fun Y y => (s Y y).2.1⟩,fun z hz => orthogonal _ ((mem_iff cp z).mpr hz),
    fun Y y => ⟨(s Y y).1,(s Y y).2.2⟩⟩

theorem Solves.unique (h : Solves D w B) (cp : IsCompact (closure D)) :
    ∃! v : ShellL2 D, Least D w v := by
  obtain ⟨a,_,split⟩ := h.minimum cp
  refine ⟨_,a,?_⟩
  intro u b
  exact Lp.ext ((split u b.1).2.mp (le_antisymm (b.2 _ a.1) (a.2 _ b.1)))

theorem Solves.independent (h : Solves D w B) (cp : IsCompact (closure D))
    {Y : Space → Space} (y : Solves D w Y) :
    project D (h.1.toLp B) = project D (y.1.toLp Y) :=
  (h.unique cp).unique (h.minimum cp).1 (y.minimum cp).1

theorem response {Ψ : Space ≃ₜ Space} {V : Space → Space} {h : Label}
    (r : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z)))
    {W : Set Space} (ow : IsOpen W) (cw : IsCompact (closure W))
    (sw : Ψ '' closure (core o.R o.z) ⊆ W) (supp : tsupport V ⊆ W)
    (cv : ContDiff ℝ 1 V)
    {Ω : Set Space} (op : IsOpen Ω) (subΩ : closure (W \ Ψ '' core o.R o.z) ⊆ Ω)
    (cb : ContDiffOn ℝ 1 B Ω)
    (tan : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q) :
    Solves (W \ Ψ '' core o.R o.z) (fun A => -wallPair Ψ o h B A) (frozen V B) := by
  have cp : IsCompact (closure (W \ Ψ '' core o.R o.z)) :=
    cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  exact ⟨frozen_local_mem cp op subΩ cv cb,
    fun _ ca => r.closed_exterior_local o oo axis co ow cw sw supp cv op subΩ cb tan proj ca⟩

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
