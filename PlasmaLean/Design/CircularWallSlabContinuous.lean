/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkShellEndpoints

/-! # Continuity and size of oriented normal slab integrals -/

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

theorem slab_continuous {δ : ℝ} (pd : 0 < δ) {F : BoxPoint → ℝ}
    (cf : ContinuousOn F (Icc (-δ) δ ×ˢ angularCell)) {h : Label} (ch : Continuous h)
    (small : ∀ q ∈ angularCell, |h q| ≤ δ) :
    ContinuousOn (fun q => ∫ r in (0:ℝ)..h q, F (r,q)) angularCell := by
  let G := fun q : angularCell => fun r : ℝ => F (max (-δ) (min δ r),q)
  have cg : Continuous (Function.uncurry G) := by
    apply cf.comp_continuous (show Continuous (fun p : angularCell × ℝ =>
      (max (-δ) (min δ p.2), (p.1 : Plane))) by fun_prop)
    exact fun p => ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, p.1.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume) cg (ch.comp continuous_subtype_val) using 1
  funext q
  apply intervalIntegral.integral_congr
  intro t ht
  have m : t ∈ Icc (-δ) δ := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-δ) δ by
    constructor <;> linarith) (abs_le.mp (small q q.property)) ht
  simp only [G,min_eq_right m.2,max_eq_right m.1]

theorem slab_norm {M : ℝ} (pm : 0 < M) {δ : ℝ} {f : ℝ → ℝ}
    (bd : ∀ r ∈ Icc (-δ) δ, ‖f r‖ ≤ M * |r|) {h : ℝ} (sm : |h| ≤ δ) :
    ‖∫ r in (0:ℝ)..h, f r‖ ≤ M * |h|^2 := by
  rw [sq,← mul_assoc]
  suffices ‖∫ r in (0:ℝ)..h, f r‖ ≤ M * |h| * |h-0| by simpa using this
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have le : |r| ≤ |h| := abs_le.mpr (uIcc_subset_Icc
    (show (0:ℝ) ∈ Icc (-|h|) |h| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (abs_le.mp (le_refl |h|)) (uIoc_subset_uIcc hr))
  exact (bd r (abs_le.mp (le.trans sm))).trans (mul_le_mul_of_nonneg_left le pm.le)

end Persist

end PlasmaLean.Circular.Construction.Flow
