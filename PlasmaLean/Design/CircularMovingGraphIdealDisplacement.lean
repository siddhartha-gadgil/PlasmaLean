/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealProjection

/-! # Sufficient test for ideal stability via the two-face pressure pairing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy
open CoilControl SmoothBoundary
open scoped RealInnerProductSpace
variable {i o : CurvedFace} {h k : AnglePoint → ℝ}

/-- Linearized flux freezing in a plasma region. -/
def frozen (V B : Space → Space) := fieldCurl (fun y => cross (V y) (B y))

theorem frozen_finite {V B : Space → Space} (cv : ContDiff ℝ 2 V)
    (kv : HasCompactSupport V) (cb : ContDiff ℝ 2 B) (U : Set Space) :
    MemLp (frozen V B) 2 (volume.restrict U) := by
  have ca : ContDiff ℝ 2 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  have ka : HasCompactSupport (fun y => cross (V y) (B y)) := by
    refine kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear (V x) _ = _
    rw [hx,map_zero]
    rfl
  exact CurvedFace.curl_L2 ca ka U

/-- Ideal displacements may slip tangentially along the inner interface. Only
the normal velocities must agree. The exterior field is tested weakly, so
a fixed conducting wall can be modeled by extending its variation by zero. -/
structure Displacement (i o : CurvedFace) (h k : AnglePoint → ℝ)
    (V W F G Z : Space → Space) : Prop where
  cv : ContDiff ℝ 2 V
  kv : HasCompactSupport V
  cw : ContDiff ℝ 2 W
  kw : HasCompactSupport W
  cf : ContDiff ℝ 2 F
  cg : ContDiff ℝ 2 G
  fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q)
  gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q)
  go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q)
  vi : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = h q
  wi : ∀ q, ⟪W (i.toTestFace.map q),i.N q⟫ = h q
  wo : ∀ q, ⟪W (o.toTestFace.map q),o.N q⟫ = k q
  mz : MemLp Z 2 (volume.restrict (core o.R o.z)ᶜ)
  tz : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in (core o.R o.z)ᶜ, ⟪Z x,gradient φ x⟫) = -shapeWork o o.Y k (gradient φ)

variable {V W F G Z : Space → Space} (v : Displacement i o h k V W F G Z)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)

include v oi oo axis ci co nest in
theorem Displacement.variations :
    Variations i o h k (frozen V F) (frozen W G) Z :=
  ⟨frozen_finite v.cv v.kv v.cf _,frozen_finite v.cw v.kw v.cg _,v.mz,
    fun _ c _ => i.graph_interior_flux oi axis ci v.cv v.cf v.fi v.vi c,
    fun _ c _ => i.graph_shell_flux o oi oo axis ci co nest v.cw v.cg v.gi v.go v.wi v.wo c,
    v.tz⟩

/-- Twice the ideal energy variation in the convention where the layer fields
already include their amplitudes. -/
def quadratic (i o : CurvedFace) (h k : AnglePoint → ℝ)
    (V W F G Z : Space → Space) (μ γ p q : ℝ) :=
  μ⁻¹ * (stackCost i o (frozen V F) (frozen W G) Z + normalWork i h h + normalWork o k k) +
    γ * p * (∫ x in core i.R i.z, fieldDiv V x ^ 2) +
    γ * q * (∫ x in core o.R o.z \ core i.R i.z, fieldDiv W x ^ 2)

include v oi oo axis ci co nest in
/-- A sufficient stability test, allowing a semidefinite form and arbitrary
tangential slip. The pressure pairing has the inward normal convention. -/
theorem Displacement.lower (a : ShapeDerivative i o h k)
    {μ γ p q : ℝ} (pm : 0 < μ) (pg : 0 ≤ γ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    μ⁻¹ * (-a.pairing h k) ≤ quadratic i o h k V W F G Z μ γ p q := by
  rw [quadratic,(v.variations oi oo axis ci co nest).split a oi oo axis ci co nest]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pq)
    (integral_nonneg fun _ => sq_nonneg _)))
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pp)
    (integral_nonneg fun _ => sq_nonneg _)))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (stackCost_nonneg _ _ _ _ _))
    (inv_nonneg.mpr pm.le)

end Persist.LocalEnergy
end PlasmaLean.Circular.Construction.Flow
