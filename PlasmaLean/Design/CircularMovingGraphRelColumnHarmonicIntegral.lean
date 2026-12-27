/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicYoung

/-! # Normal integration without normal regularity of the field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

variable {α B R b : ℝ} {A W f : Y → ℝ} {E : ℝ → Space}

theorem integrable_energy (α : ℝ) (cw : Continuous W)
    (pb : 0 < b) (off : ∀ y, ‖y.2‖ < b → W y = 0)
    (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f) :
    Integrable (dissipation α W f) := by
  have j : Continuous (fun y => W y * (α / ‖y.2‖^3)) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y.2 = 0
    · have u : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
        (continuous_snd.norm.continuousAt).eventually (gt_mem_nhds (by simpa [h] using pb))
      exact continuousAt_const (y := (0:ℝ)) |>.congr (u.mono (fun x hx => by simp [off x hx]))
    exact cw.continuousAt.mul (continuousAt_const.div (continuous_snd.norm.pow 3).continuousAt
      (by simp [h]))
  have k : HasCompactSupport (fun y => ∑ i, rotation i f y ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact s.isCompact
    intro y hy
    by_contra h
    apply hy
    simp [rotation,fderiv_of_notMem_tsupport ℝ h]
  exact (j.mul (continuous_finsetSum _ fun i _ =>
    (rotation_smooth c i).continuous.pow 2)).integrable_of_hasCompactSupport k.mul_left

theorem integrable_harmonic (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (m : Continuous A) (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B) :
    Integrable (fun y : Y => A y * ⟪y.2,E y.1⟫ * f y^2) := by
  have k : HasCompactSupport (fun y => f y^2) := by simp_rw [sq]; exact s.mul_right
  have t : Integrable (fun y => |A y| * (‖y.2‖ * B) * f y^2) :=
    ((m.abs.mul (continuous_snd.norm.mul continuous_const)).mul
      (c.continuous.pow 2)).integrable_of_hasCompactSupport k.mul_left
  have cf := c.continuous
  refine t.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have a : ∀ᵐ y : Y, ‖E y.1‖ ≤ B := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [a] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (f y))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    (abs_nonneg _)) (sq_nonneg _)

theorem flux_meas (ca : Continuous A) (cf : ContDiff ℝ ∞ f) (e : Measurable E) :
    Measurable (flux A f E) := by
  have r (i : Fin 3) : Continuous (rotation i f) := (rotation_smooth cf i).continuous
  have u (i : Fin 3) : Continuous (axisVelocity i) := (axisVelocity_smooth (n:=∞) i).continuous
  have v := cf.continuous
  unfold flux
  fun_prop

/-- Integration by parts for an electric field merely measurable in z.
Only momentum derivatives of the frozen harmonic enter the argument. -/
theorem spatial_identity (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (m : ContDiff ℝ ∞ A) (rad : ∀ z p q, ‖p‖ = ‖q‖ → A (z,p) = A (z,q))
    (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B) (j : Integrable (flux A f E)) :
    (∫ y : Y, A y * ⟪y.2,E y.1⟫ * f y^2) = ∫ y, flux A f E y := by
  have l := integrable_harmonic c s m.continuous e h
  change (∫ y : Y, A y * ⟪y.2,E y.1⟫ * f y^2 ∂(volume : Measure ℝ).prod volume) =
    ∫ y : Y, flux A f E y ∂(volume : Measure ℝ).prod volume
  rw [integral_prod _ l,integral_prod _ j]
  apply integral_congr_ae
  filter_upwards with z
  have t : HasCompactSupport (fun p => f (z,p)) := by
    apply HasCompactSupport.of_support_subset_isCompact (s.isCompact.image continuous_snd)
    exact fun p a => ⟨(z,p),subset_tsupport _ a,rfl⟩
  simp only [flux,rotation_eq c]
  exact identity (c.comp (contDiff_const.prodMk contDiff_id))
    (m.comp (contDiff_const.prodMk contDiff_id)) t (rad z) (E z)

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
