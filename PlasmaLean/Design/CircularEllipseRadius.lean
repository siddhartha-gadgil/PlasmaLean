/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Elliptical polar coordinates near the section origin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Control Filter Topology

private def ellipseCoord (A B : ℝ) (z : Plane) : ℂ :=
  (z.1/A : ℝ) - (z.2/B : ℝ)*Complex.I

private theorem polar_decomp {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (z : Plane) :
    z = ‖ellipseCoord A B z‖ • ellipse A B (ellipseCoord A B z).arg := by
  let w := ellipseCoord A B z
  change z = ‖w‖ • ellipse A B w.arg
  ext <;> simp only [ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · rw [mul_left_comm,Complex.norm_mul_cos_arg]
    simp [w,ellipseCoord]
    field_simp
  · rw [mul_left_comm,Complex.norm_mul_sin_arg]
    simp [w,ellipseCoord]
    field_simp

/-- Every sufficiently small nonzero launch has a positive elliptical
radius below the requested bound, with no restriction on its angle. -/
theorem ellipse_radius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0:Plane), ∃ (e α : ℝ), 0 < e ∧ e < δ ∧
      z = e • ellipse A B α := by
  intro δ hδ
  have hc : Continuous (ellipseCoord A B) := by unfold ellipseCoord; fun_prop
  have small : ∀ᶠ z in 𝓝 (0:Plane), ‖ellipseCoord A B z‖ < δ :=
    hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa [ellipseCoord] using hδ))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  have he := polar_decomp hA.ne' hB.ne' z
  refine ⟨_,_,?_,hz,he⟩
  apply norm_pos_iff.mpr
  intro h
  apply hn
  simpa [h] using he

theorem ellipse_surj {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (z : Plane) :
    ∃ r α : ℝ, z = r • ellipse A B α := ⟨_,_,polar_decomp ha hb z⟩

private theorem ellipse_scaled_dot {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (r α : ℝ) :
    ellipseDot A B (r • ellipse A B α) (r • ellipse A B α) = r^2*A*B := by
  simp only [ellipseDot,ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  linear_combination r^2 * sin_sq_add_cos_sq α

/-- The linearized return preserves the quadratic form of its invariant ellipse. -/
theorem ellipse_invariant (A B : ℝ) (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (z : Plane) :
    ellipseDot A B (monodromy z) (monodromy z) = ellipseDot A B z z := by
  by_cases hA : A = 0
  · simp [hA,ellipseDot]
  by_cases hB : B = 0
  · simp [hB,ellipseDot]
  rw [polar_decomp hA hB z,monodromy_smul,ellipse_shift A B _ ha hb,
    ellipse_scaled_dot hA hB,ellipse_scaled_dot hA hB]

end PlasmaLean.Circular.Construction.Flow
