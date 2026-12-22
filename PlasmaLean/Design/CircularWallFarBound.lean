/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterShellEndpoints

/-! # Inner response controlled by the weighted surface mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

namespace CurvedFace

theorem far_bound (i : CurvedFace) {A : Space → Space} (ca : Continuous (A ∘ i.toTestFace.map)) :
    ∃ M : ℝ, 0 < M ∧ ∀ Φ, SmoothPath Φ → ∀ L : ℝ,
      (i.innerResponse Φ L A)^2 ≤ L^2 * M * i.mass (i.density (i.normalSpeed Φ)) := by
  let P := fun x => inner ℝ (i.X x) (A x)
  let G := fun q => (P (i.toTestFace.map q) : ℂ) / (i.speed q : ℂ)
  have cp : Continuous (P ∘ i.toTestFace.map) := i.ax.continuous.inner ca
  have nz (q) : (i.speed q : ℂ) ≠ 0 := by exact_mod_cast (i.pos.trans_le (i.le q)).ne'
  have cg : Continuous G := (Complex.continuous_ofReal.comp cp).div
    (Complex.continuous_ofReal.comp i.an.continuous) nz
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have pg := faceCost_nonneg cg
  refine ⟨(faceCost G+1)/c^2,by positivity,?_⟩
  intro Φ m L
  let ρ := i.density (i.normalSpeed Φ)
  have cw : Continuous (i.weighted ρ) :=
    (((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
      (i.speed_continuous m))).mul (Complex.continuous_ofReal.comp i.an.continuous)
  have e : i.weighted ρ * G = ρ * fun q => (P (i.toTestFace.map q) : ℂ) := by
    funext q
    simp only [ClockFace.weighted,Pi.mul_apply,G,mul_assoc,mul_div_cancel₀ _ (nz q)]
  have bound := face_cauchy cw cg
  rw [e,i.real_action m cp,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] at bound
  have b : (i.surfaceRate Φ P)^2 ≤ ((faceCost G+1)/c^2) * i.mass ρ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2),mul_comm, mul_comm (faceCost G+1)]
    exact bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (faceCost_nonneg cw))
  have scale : i.innerResponse Φ L A = L * i.surfaceRate Φ P := by
    unfold innerResponse surfaceRate P
    rw [← integral_const_mul]
    simp only [Pi.smul_apply,real_inner_smul_left]
    congr 1
    funext q
    ring
  rw [scale,mul_pow,mul_assoc (L^2)]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg L)

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
