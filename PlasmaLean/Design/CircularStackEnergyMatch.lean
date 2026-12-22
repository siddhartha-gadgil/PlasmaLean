/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergyCore

/-! # Vanishing of the matched harmonic extension by truncated energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

/-- Classical harmonic data on one side of a surface. Extensions need only
satisfy the differential equations on that side, with decay at infinity.
The interior extension can be cut off outside a compact neighbourhood. -/
structure HarmonicSide (D : Set Space) where
  u : Space → ℝ
  Y : Space → Space
  cu : ContDiff ℝ 1 u
  cy : ContDiff ℝ 1 Y
  decay : Tendsto u (cocompact Space) (𝓝 0)
  grad : ∀ x ∈ D, ∀ v, fderiv ℝ u x v = inner ℝ (Y x) v
  harm : ∀ x ∈ D, fieldDiv Y x = 0

namespace HarmonicSide

variable {D : Set Space} (a : HarmonicSide D)

def flux (ε : ℝ) := (trim ε ∘ a.u) • a.Y

theorem smooth (ε : ℝ) : ContDiff ℝ 1 (a.flux ε) :=
  ((trim_reg ε).comp a.cu).smul a.cy

theorem compact {ε : ℝ} (pe : 0 < ε) : HasCompactSupport (a.flux ε) :=
  (trim_support pe a.decay).smul_right

theorem cost (ε : ℝ) (x : Space) (hx : x ∈ D) :
    fieldDiv (a.flux ε) x = max (|a.u x|-ε) 0 * ‖a.Y x‖^2 :=
  trim_div a.cu a.cy (a.grad x hx) (a.harm x hx) ε

theorem sign (ε : ℝ) (x : Space) (hx : x ∈ D) :
    0 ≤ fieldDiv (a.flux ε) x := by
  rw [a.cost ε x hx]
  exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

end HarmonicSide

theorem matched_zero {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (op : IsOpen (core R z)) (cp : IsCompact (closure (core R z)))
    (a : HarmonicSide (core R z)) (b : HarmonicSide (core R z)ᶜ)
    (tr : ∀ y, a.u (torusMap R z y) = b.u (torusMap R z y))
    (tan : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v =
      a.Y (torusMap R z y) - b.Y (torusMap R z y)) :
    ∀ x ∈ closure (core R z), a.Y x = 0 := by
  apply gradient_zero op a.cy.continuous a.grad
  intro ε pe x hx
  rw [← a.cost ε x hx]
  refine div_zero emb op cp (a.smooth ε) (b.smooth ε) (a.compact pe) (b.compact pe)
    ?_ (a.sign ε) (b.sign ε) x (subset_closure hx)
  intro y
  obtain ⟨v,hv⟩ := tan y
  refine ⟨trim ε (a.u (torusMap R z y)) • v,?_⟩
  change _ = trim ε (a.u (torusMap R z y)) • a.Y (torusMap R z y) -
    trim ε (b.u (torusMap R z y)) • b.Y (torusMap R z y)
  rw [map_smul,hv,smul_sub,tr]

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
