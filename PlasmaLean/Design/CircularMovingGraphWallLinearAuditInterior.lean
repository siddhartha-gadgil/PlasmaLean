/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditReduction

/-! # A local approximation criterion using only bounded graph cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {D : Set Space} {B : Space → Space} {x : ShellL2 D}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The approximants are compact in the open region and need only
converge against smooth tests. Their derivatives need not converge. -/
def InteriorApprox (D : Set Space) (B : Space → Space) (x : ShellL2 D) : Prop :=
  ∃ (Z : ℕ → Space → Space) (M : ℝ),
    (∀ n, ContDiff ℝ 1 (Z n) ∧ tsupport (Z n) ⊆ interior D ∧
      Load.energy D (Z n) ≤ M ∧ Load.energy D (frozen (Z n) B) ≤ M ∧
      (∫ y in D, fieldDiv (Z n) y ^ 2) ≤ M) ∧
    ∀ A : Space → Space, ContDiff ℝ 1 A →
      Tendsto (fun n => ∫ y in D, ⟪Z n y,A y⟫) atTop (𝓝 (∫ y in D, ⟪x y,A y⟫))

def ApproximatesZero (D : Set Space) (B : Space → Space) : Prop :=
  ∀ x : ShellL2 D, ZeroGraph D B x → InteriorApprox D B x

theorem physical_unique (cp : IsCompact (closure D))
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D) {x y : ShellL2 D}
    (h : ∀ A : Space → Space, ContDiff ℝ 1 A →
      (∫ t in D, ⟪x t,A t⟫) = (∫ t in D, ⟪y t,A t⟫)) :
    x = y := by
  have c : Strong D (fun _ => (x-y : ShellL2 D)) (x-y) := by
    refine ⟨fun _ => Lp.memLp _,?_⟩
    have e : (Lp.memLp (x-y)).toLp (x-y : ShellL2 D) = x-y :=
      Lp.ext (Lp.memLp (x-y)).coeFn_toLp
    simp only [e]
    exact tendsto_const_nhds
  apply sub_eq_zero.mp
  apply c.test_zero cp ae
  intro A d _ _
  have e := h A d
  simp only [tested (mem cp d.continuous),inner_sub_left] at e ⊢
  rw [e,sub_self]
  exact tendsto_const_nhds

theorem physical_limit (cp : IsCompact (closure D))
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    {l : Filter ℕ} [l.NeBot] (p : l ≤ atTop)
    {Z : ℕ → Space → Space} (c : ∀ n, Continuous (Z n))
    (t : ∀ A : Space → Space, ContDiff ℝ 1 A →
      Tendsto (fun n => ∫ y in D, ⟪Z n y,A y⟫) atTop (𝓝 (∫ y in D, ⟪x y,A y⟫)))
    {a : ℕ → E} {b : E} (v : ∀ T : E →L[ℝ] ℝ, Tendsto (T ∘ a) l (𝓝 (T b)))
    (L : E →L[ℝ] ShellL2 D) (e : ∀ n, L (a n) = (mem cp (c n)).toLp (Z n)) :
    L b = x := by
  apply physical_unique cp ae
  intro A h
  have m := mem cp h.continuous
  have r := v ((innerSL ℝ (m.toLp A)).comp L)
  rw [tested m,real_inner_comm]
  refine tendsto_nhds_unique (r.congr' (Eventually.of_forall fun n => ?_)) ((t A h).mono_left p)
  change ⟪m.toLp A,L (a n)⟫ = _
  rw [e,real_inner_comm,← tested m]
  apply integral_congr_ae
  filter_upwards [(mem cp (c n)).coeFn_toLp] with z hz
  rw [hz]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
