/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTranslatedStep

/-! # Bounds for translation columns of the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


theorem translation_slopes {b M ε : ℝ} {Z : ℂ → Angles}
    (pb : 0 < b) (sm : ε ≤ 1/4) (pm : 2 ≤ M)
    (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Z z)
    (per : ∀ z, Z (z+2*π) = Z z + ((2*π,0) : Angles))
    (real : ∀ t : ℝ, RealPair (Z t))
    (close : ∀ z : ℂ, |z.im| < b → ‖deriv Z z - (1,0)‖ ≤ ε) (Ω : ℝ) :
    ∃ X Y D : ℂ → ℂ, Band b M X ∧ Band b ε Y ∧ Band b M D ∧
      RealLine X ∧ RealLine Y ∧ RealLine D ∧ avg X = 1 ∧ avg Y = 0 ∧
      (∀ x : ℝ, 3/4 ≤ (D x).re) ∧ ∀ z : ℂ, |z.im| < b →
        X z = (deriv Z (z+Ω)).1 ∧ Y z = -(deriv Z (z+Ω)).2 ∧ D z = (X z)⁻¹ ∧ X z ≠ 0 := by
  let U := fun z : ℂ => deriv Z (z+Ω)
  let X := fun z => (U z).1
  let Y := fun z => -(U z).2
  let D := fun z => (X z)⁻¹
  have d (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ U z := by
    have op : IsOpen {z : ℂ | |z.im| < b} := isOpen_lt Complex.continuous_im.abs continuous_const
    have dz : DifferentiableOn ℂ Z {z : ℂ | |z.im| < b} :=
      fun z uz => (hol z uz).differentiableWithinAt
    have a : AnalyticAt ℂ Z (z+Ω) := dz.analyticAt (op.mem_nhds (by simpa using hz))
    exact a.deriv.differentiableAt.comp z (f := fun w : ℂ => w+Ω) (by fun_prop)
  have pp (z : ℂ) : U (z+2*π) = U z := by
    unfold U
    rw [add_right_comm z _ (Ω:ℂ),deriv,deriv,← fderiv_comp_add_right,funext per,fderiv_add_const]
  have r (t : ℝ) : RealPair (U t) := by
    simpa [U] using real_tangent real (t+Ω) (hol _ (by simp [pb]))
  have c (z : ℂ) (hz : |z.im| < b) : ‖U z - (1,0)‖ ≤ ε := close _ (by simpa using hz)
  have bound (z : ℂ) (hz : |z.im| < b) : ‖X z - 1‖ ≤ 1/4 :=
    (norm_fst_le _).trans ((c z hz).trans sm)
  have low (z : ℂ) (hz : |z.im| < b) : 3/4 ≤ (X z).re ∧ (X z).re ≤ 5/4 := by
    have a := abs_le.mp ((Complex.abs_re_le_norm _).trans (bound z hz))
    simp only [Complex.sub_re,Complex.one_re] at a
    constructor <;> linarith
  have lb (z : ℂ) (hz : |z.im| < b) : 3/4 ≤ ‖X z‖ :=
    (low z hz).1.trans (Complex.re_le_norm _)
  have nz (z : ℂ) (hz : |z.im| < b) : X z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (lb z hz))
  have ri (t : ℝ) : D t = ((X t).re : ℂ)⁻¹ := by
    have a : X t = ((X t).re : ℂ) := Complex.ext rfl (r t).1
    exact congrArg Inv.inv a
  obtain ⟨ax,ay⟩ := slope_mean pb hol per Ω
  refine ⟨X,Y,D,⟨fun z hz => (d z hz).fst,?_,fun z => by simp [X,pp]⟩,
    ⟨fun z hz => (d z hz).snd.neg,?_,fun z => by simp [Y,pp]⟩,
    ⟨fun z hz => (d z hz).fst.inv (nz z hz),?_,fun z => by simp [D,X,pp]⟩,
    fun t => (r t).1,?_,?_,ax,?_,?_,fun z hz => ⟨rfl,rfl,rfl,nz z hz⟩⟩
  · intro z hz
    have a := norm_sub_norm_le (X z) 1
    rw [norm_one] at a
    linarith [bound z hz]
  · intro z hz
    simpa [Y] using (norm_snd_le _).trans (c z hz)
  · intro z hz
    unfold D
    rw [norm_inv]
    have a := lb z hz
    exact le_trans ((inv_le_comm₀ (by linarith : 0 < ‖X z‖) (by norm_num : (0:ℝ) < 2)).mpr
      (by linarith)) pm
  · intro t
    simp [Y,(r t).2]
  · intro t
    rw [ri,← Complex.ofReal_inv,Complex.ofReal_im]
  · rw [avg_eq] at ay ⊢
    simp only [Y,U,intervalIntegral.integral_neg,mul_neg,ay,neg_zero]
  · intro t
    rw [ri,← Complex.ofReal_inv,Complex.ofReal_re]
    obtain ⟨l,u⟩ := low t (by simp [pb])
    apply (le_inv_comm₀ (by norm_num : (0:ℝ) < 3/4) (by linarith : 0 < (X t).re)).mpr
    linarith

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
