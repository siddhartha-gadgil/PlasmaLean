/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2NormalPhysical

/-! # All four projected loads have the original sharp test bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

def NormalZero (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X : Space → Space) (f : Label) :=
  ∀ᵐ q ∂cellMeasure, f q * ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0

def CompatibleHeights (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (X Y Z : Space → Space) (f g : Label) : Prop :=
  NormalZero i Ψ X f ∧ NormalZero i Ψ Y f ∧ NormalZero o Ψ Y g ∧ NormalZero o Ψ Z g

/-- The full flux equations force each nonzero normal height to be
supported on the set where both one-sided traces are tangent. -/
theorem compatible_heights (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (a : Traces i l Ψ ε X Y) (b : Traces o l Ψ ε Y Z)
    (h : Square f) (k : Square g)
    (load : PulledLoads i o (W \ core o.R o.z) (pullDensity i Ψ X)
      (pullDensity i Ψ Y) (pullDensity o Ψ Y) (pullDensity o Ψ Z) f g E) :
    CompatibleHeights i o Ψ X Y Z f g := by
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have sub : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq r.oi]
      exact subset_union_right
    exact Disjoint.mono_left (sub.trans r.nest) o.core_off
  have cm : IsCompact (closure (middleDomain i o)) :=
    r.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have cw : IsCompact (closure (W \ core o.R o.z)) :=
    u.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  refine ⟨normal_physical (E:=2*E) sep.symm r.dom.ci h c iv a.cx (fun T t _ => load.first T t),
    normal_physical (E:=2*E) sep.symm cm h c iv a.cy ?_,
    normal_physical (E:=2*E) sep cm k c iv b.cx ?_,
    normal_physical (E:=2*E) sep cw k c iv b.cy (fun T t _ => load.last T t)⟩
  · intro T t z
    have van : o.loadWork g (pullDensity o Ψ Y) T = 0 := by simp [loadWork,z]
    simpa only [van,sub_zero] using load.middle T t
  intro T t z
  have van : i.loadWork f (pullDensity i Ψ Y) T = 0 := by simp [loadWork,z]
  simpa only [van,zero_sub,neg_sq] using load.middle T t

theorem CompatibleHeights.project (a : CompatibleHeights i o Ψ X Y Z f g)
    (h : PulledLoads i o D (pullDensity i Ψ X) (pullDensity i Ψ Y)
      (pullDensity o Ψ Y) (pullDensity o Ψ Z) f g E) :
    PulledLoads i o D (pullDensity i Ψ (projected i Ψ X)) (pullDensity i Ψ (projected i Ψ Y))
      (pullDensity o Ψ (projected o Ψ Y)) (pullDensity o Ψ (projected o Ψ Z)) f g E := by
  obtain ⟨j,k,m,n⟩ := a
  refine ⟨h.nonneg,?_,?_,?_⟩
  · intro T t
    rw [replace_load j]
    exact h.first T t
  · intro T t
    rw [replace_load k,replace_load m]
    exact h.middle T t
  intro T t
  rw [replace_load n]
  exact h.last T t

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
