/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicIntegrable

/-! # Weighted drift with an explicit cutoff residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

open Flight Flight.Species Kernel.Local.Reaction

private theorem pieces {D H T K : Y → ℝ} (hd : Integrable D) (hh : Integrable H)
    (ht : Integrable T) (j : ∀ y, D y = H y + T y + K y) :
    Integrable (fun y => |K y|) ∧
    |∫ y, D y| ≤ |∫ y, H y| + |∫ y, T y| + ∫ y, |K y| := by
  have q : Integrable K := (hd.sub (hh.add ht)).congr (Eventually.of_forall fun y => by
    rw [Pi.sub_apply,Pi.add_apply,j,add_sub_cancel_left])
  refine ⟨q.abs,?_⟩
  simp_rw [j]
  erw [integral_add (hh.add ht) q,integral_add hh ht]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) abs_integral_le_integral_abs)

variable {α A R b : ℝ} {χ f : Y → ℝ} {u : ℝ → ℝ}
    (e : ℝ) (i : Fin 6) {E B : ℝ → Space}

/-- Absolute cost of moving through the two radial ends and the spatial
end of a compact annular cutoff. -/
def rim (e : ℝ) (i : Fin 6) (E B : ℝ → Space) (χ : Y → ℝ) (u : ℝ → ℝ) (f : Y → ℝ) (y : Y) :=
  beta y.1 * |fderiv ℝ χ y (velocityField e E B i y)| * u ‖y.2‖ * f y^2

theorem rim_eq (E B : ℝ → Space) (h : Annulus b R χ) (d : Profile u) (f : Y → ℝ) :
    (fun y : Y => |beta y.1 * fderiv ℝ χ y (velocityField e E B i y) * u ‖y.2‖ * f y^2|) =
      rim e i E B χ u f := by
    funext y
    by_cases k : ‖y.2‖ < b
    · have t : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
        continuous_snd.norm.continuousAt.eventually (gt_mem_nhds k)
      have j : χ =ᶠ[𝓝 y] fun _ => 0 := t.mono fun x hx => h.off x hx
      simp [rim,j.fderiv_eq]
    simp only [rim,abs_mul,abs_of_pos (beta_pos _),abs_of_nonneg (sq_nonneg (f y)),
      abs_of_nonneg (d.pos _ (h.pos.trans_le (not_lt.mp k)))]

private theorem split_drift (h : Annulus b R χ) (d : Profile u) (cf : ContDiff ℝ ∞ f)
    (m : Measurable E) (n : Measurable B) (a : ∀ z, ‖E z‖ ≤ A) (l : ∀ z, ‖B z‖ ≤ A) :
    Integrable (rim e i E B χ u f) ∧
    |∫ y, fderiv ℝ (weight χ u) y (velocityField e E B i y) * f y^2| ≤
      |∫ y : Y, weight χ (radialSlope u) y * ⟪y.2,charges e i • E y.1⟫ * f y^2| +
        (∫ y, weight χ u y * f y^2) + ∫ y, rim e i E B χ u f y := by
  have td := (square_drift e i m n a l ((weight_smooth h d.smooth).of_le (by simp))
    (weight_compact h u) (cf.of_le (by simp))).2.1
  have tr := integrable_radial e i h d cf m a
  have tn := integrable_transport e i h d cf m n
  let K := fun y : Y => beta y.1 * fderiv ℝ χ y (velocityField e E B i y) * u ‖y.2‖ * f y^2
  have q := pieces (K := K) td tr tn.1 (fun y => by
    rw [weight_drift e i E B h d y,add_mul,add_mul]
    rfl)
  have z := rim_eq e i E B h d f
  change (fun y => |K y|) = _ at z
  change Integrable (fun y => |K y|) ∧ _ at q
  simp only [show ∀ y, |K y| = rim e i E B χ u f y from fun y => congrFun z y] at q
  exact ⟨q.1,q.2.trans (add_le_add (add_le_add le_rfl tn.2) le_rfl)⟩

/-- Fixed-time drift estimate with only the explicit cutoff derivative
remaining. Applies to both `inverse_profile ε` and `floor_profile`. -/
theorem drift (h : Annulus b R χ) (d : Profile u) (cf : ContDiff ℝ ∞ f)
    (m : Measurable E) (n : Measurable B) (a : ∀ z, ‖E z‖ ≤ A) (l : ∀ z, ‖B z‖ ≤ A)
    (p : 0 < α) :
    Integrable (rim e i E B χ u f) ∧
    |∫ y, fderiv ℝ (weight χ u) y (velocityField e E B i y) * f y^2| ≤
      ((∫ y, dissipation α (weight χ u) f y) +
        27*(‖charges e i‖*A)^2*R/α * (∫ y, weight χ u y * f y^2))/2 +
        (∫ y, weight χ u y * f y^2) + ∫ y, rim e i E B χ u f y := by
  have q := split_drift e i h d cf m n a l
  refine ⟨q.1,q.2.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)⟩
  refine compact_estimate (E := fun z => charges e i • E z) h d cf ?_ ?_ p
  · exact (measurable_const (a:=charges e i)).smul m
  exact Eventually.of_forall fun z => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (a _) (norm_nonneg _)

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
