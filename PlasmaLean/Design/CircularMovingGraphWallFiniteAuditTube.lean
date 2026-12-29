/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedTrial

/-! # Euclidean normal coordinates on the two corrected plasma interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {O W : Set Space} {a d : ℝ}

/-- The collar distance is measured along the actual unit normal after moving the face. -/
def tube (Ψ : Space ≃ₜ Space) (i : CurvedFace) (x : BoxPoint) : Space :=
  movedPoint Ψ i x.2 + x.1 • movedNormal Ψ i x.2

/-- Normal distance zero recovers the corrected sheet. -/
theorem tube_zero (Ψ : Space ≃ₜ Space) (i : CurvedFace) (p : Plane) :
    tube Ψ i (0,p) = movedPoint Ψ i p := by simp [tube]

/-- The corrected normal collar is twice continuously differentiable. -/
theorem tube_smooth (h : RegularMove Ψ) (i : CurvedFace) :
    ContDiff ℝ 2 (tube Ψ i) :=
  (((h.smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ 15)).comp i.ak.contDiff).comp contDiff_snd).add
    (contDiff_fst.smul (((h.normal_smooth i).of_le (by norm_num)).comp contDiff_snd))

/-- On the sheet the differential is the sum of the transported tangent and the normal. -/
theorem tube_deriv (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) (w : BoxPoint) :
    fderiv ℝ (tube Ψ i) (0,p) w =
      fderiv ℝ Ψ (i.toTestFace.map p) (fderiv ℝ i.toTestFace.map p w.2) +
        w.1 • movedNormal Ψ i p := by
  have u := (h.smooth.differentiable (by norm_num) (i.toTestFace.map p)).hasFDerivAt.comp p
    (i.ak p trivial).differentiableAt.hasFDerivAt
  have n := ((h.normal_smooth i).differentiable (by norm_num) p).hasFDerivAt
  have dh := (u.comp ((0 : ℝ),p) (hasFDerivAt_snd (𝕜 := ℝ))).add
    ((hasFDerivAt_fst (𝕜 := ℝ)).smul (n.comp (0,p) (hasFDerivAt_snd (𝕜 := ℝ))))
  change fderiv ℝ ((Ψ ∘ i.toTestFace.map) ∘ Prod.snd +
    (Prod.fst : BoxPoint → ℝ) • (movedNormal Ψ i ∘ Prod.snd)) (0,p) w = _
  rw [dh.fderiv]
  simp
  rfl

/-- The transported tangent space annihilates the corrected conormal. -/
theorem moved_perp (h : RegularMove Ψ) (i : CurvedFace) (p v : Plane) :
    ⟪fderiv ℝ Ψ (i.toTestFace.map p) (fderiv ℝ i.toTestFace.map p v),movedNormal Ψ i p⟫ = 0 := by
  rw [movedNormal, conormal, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    (h.invert _).inverse_apply_self, i.normal, mul_zero]

/-- The corrected coordinates are nonsingular at every point of the zero section. -/
theorem tube_immersion (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) :
    Function.Injective (fderiv ℝ (tube Ψ i) (0,p)) := by
  intro x y he
  rw [tube_deriv h, tube_deriv h] at he
  have hr := congrArg (fun z => ⟪z,movedNormal Ψ i p⟫) he
  simp only [inner_add_left, real_inner_smul_left, moved_perp h,
    real_inner_self_eq_norm_sq,h.normal_unit,one_pow,mul_one,zero_add] at hr
  rw [hr] at he
  have he' := congrArg (fderiv ℝ Ψ (i.toTestFace.map p)).inverse (add_right_cancel he)
  rw [(h.invert _).inverse_apply_self, (h.invert _).inverse_apply_self] at he'
  exact Prod.ext hr (i.emb.immersion p he')

/-- Local injectivity and the two-sided local chart at each base point. -/
theorem tube_patch (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) :
    (∃ U ∈ 𝓝 (0,p), InjOn (tube Ψ i) U) ∧
    ∃ T : Space → BoxPoint, ContDiffAt ℝ 2 T (movedPoint Ψ i p) ∧
      T (movedPoint Ψ i p) = (0,p) ∧
      ∀ᶠ y in 𝓝 (movedPoint Ψ i p), tube Ψ i (T y) = y := by
  let A := (fderiv ℝ (tube Ψ i) (0,p)).toLinearMap
  have inj : Function.Injective A := tube_immersion h i p
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  let L := (LinearEquiv.ofBijective A ⟨inj,sur⟩).toContinuousLinearEquiv
  have c : ContDiffAt ℝ 2 (tube Ψ i) (0,p) := (tube_smooth h i).contDiffAt
  have d : HasFDerivAt (tube Ψ i) (L : BoxPoint →L[ℝ] Space) (0,p) :=
    (c.differentiableAt (by norm_num)).hasFDerivAt
  have s := c.hasStrictFDerivAt d (by norm_num)
  let e := s.toOpenPartialHomeomorph (tube Ψ i)
  rw [← tube_zero]
  exact ⟨⟨e.source, e.open_source.mem_nhds s.mem_toOpenPartialHomeomorph_source, e.injOn⟩,
    e.symm,c.to_localInverse d (by norm_num), s.localInverse_apply_image,
    s.eventually_right_inverse⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
