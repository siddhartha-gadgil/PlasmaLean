/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreFlow
public import PlasmaLean.Design.CircularBandAxis

/-! # Strength variation and positive angular speed in the realized core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open scoped RealInnerProductSpace Classical Topology

/-- Quantitative variation on the reference circle and uniform lower bounds
in a closed tube inside the realized plasma. The circle need not be an orbit. -/
structure CoreStrength (U : Set Space) (B : Space → Space) : Prop where
  axis : ∀ t : ℝ, |‖B (circle t)‖ - (2 - cos t)| < 1 / 4
  gap : ‖B (circle 0)‖ + 1 < ‖B (circle π)‖
  tube : ∃ r : ℝ, 0 < r ∧ cthickening r mirrorAxis ⊆ U ∩ domain ∧
    ∀ y ∈ cthickening r mirrorAxis, 1 / 2 < ‖B y‖ ∧ 1 / 2 < ⟪toroidal y, B y⟫

/-- The strength cannot be invariant under rotations about the vertical
axis, even when both evaluation points must be inside the plasma. -/
theorem CoreStrength.not_axisymmetric {U : Set Space} {B : Space → Space}
    (h : CoreStrength U B) :
    ¬ ∀ t : ℝ, ∀ x ∈ U, Design.RationalStellarator.rotZ t x ∈ U →
       ‖B (Design.RationalStellarator.rotZ t x)‖ = ‖B x‖ := by
  obtain ⟨r,pr,sub,_⟩ := h.tube
  have mem (t : ℝ) (ht : t ∈ Icc (-π) π) : circle t ∈ U :=
    (sub ((self_subset_thickening pr mirrorAxis).trans (thickening_subset_cthickening _ _) ⟨t,ht,rfl⟩)).1
  have eq : Design.RationalStellarator.rotZ π (circle 0) = circle π := by
    ext k
    fin_cases k <;> simp [Design.RationalStellarator.rotZ,circle,coordVec]
  intro inv
  have a := inv π (circle 0) (mem 0 ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩)
    (eq.symm ▸ mem π ⟨by linarith [pi_pos],le_rfl⟩)
  rw [eq] at a
  linarith [h.gap]

/-- Uniform accuracy only on the reference circle suffices. Continuity of
the interior representative then supplies a compact, positive-width tube. -/
theorem core_strength {p : Poly} {l : ℝ} {K : Set Space} {n : ℕ} {j : Jet K n}
    {a b d e : AnglePoint → Space} (hp : Seed.Fits p) (pl : 0 < l)
    (v : TraceVacuum l j a b d e) (H : Space → Space)
    (ax : mirrorAxis ⊆ core v.R v.z)
    (close : ∀ x ∈ mirrorAxis, ‖v.F x - (l • target p) x‖ < l / 4) :
    CoreStrength (core v.R v.z) (l⁻¹ • v.field H) := by
  let B := l⁻¹ • v.field H
  have inc (t : ℝ) : circle t ∈ mirrorAxis := by
    rw [← bandAxis_range]
    exact ⟨t/(2*π),by rw [bandAxis,mul_div_cancel₀ _ two_pi_pos.ne']⟩
  have err (t : ℝ) : ‖B (circle t) - target p (circle t)‖ < 1 / 4 := by
    have h := mul_lt_mul_of_pos_left (close _ (inc t)) (inv_pos.mpr pl)
    rw [← Real.norm_of_nonneg (inv_pos.mpr pl).le,← norm_smul] at h
    rw [smul_sub,Pi.smul_apply,inv_smul_smul₀ pl.ne',Real.norm_of_nonneg (inv_pos.mpr pl).le,
      ← mul_div_assoc,inv_mul_cancel₀ pl.ne'] at h
    simpa only [B,Pi.smul_apply,TraceVacuum.field,piecewise_eq_of_mem _ _ _ (ax (inc t))] using h
  have str (t : ℝ) : |‖B (circle t)‖ - (2 - cos t)| < 1 / 4 := by
    rw [← axis_strength hp]
    exact (abs_norm_sub_norm_le _ _).trans_lt (err t)
  refine ⟨str,?_,?_⟩
  · have h := abs_lt.mp (str 0)
    have g := abs_lt.mp (str π)
    rw [cos_zero] at h
    rw [cos_pi] at g
    change ‖B (circle 0)‖ + 1 < ‖B (circle π)‖
    linarith
  let W := {x | x ∈ core v.R v.z ∩ domain ∧ 1 / 2 < ‖B x‖ ∧ 1 / 2 < ⟪toroidal x, B x⟫}
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨⟨hx,hd⟩,hn,ha⟩
    have cf := v.coreVac.contDiffOn.continuousOn.continuousAt
      (v.coreVac.isOpen.mem_nhds (v.dom.first (subset_closure hx)))
    have cb : ContinuousAt B x := by
      apply ((continuousAt_const (y := l⁻¹)).smul cf).congr
      filter_upwards [v.dom.oi.mem_nhds hx] with y hy
      simp only [B,Pi.smul_apply,TraceVacuum.field,piecewise_eq_of_mem _ _ _ hy]
      rfl
    have ct := toroidal_vacuum.contDiffOn.continuousOn.continuousAt
      (toroidal_vacuum.isOpen.mem_nhds hd)
    exact Filter.inter_mem ((v.dom.oi.inter toroidal_vacuum.isOpen).mem_nhds ⟨hx,hd⟩)
      (Filter.inter_mem (cb.norm.eventually (lt_mem_nhds hn))
        ((ct.inner cb).eventually (lt_mem_nhds ha)))
  have sub : mirrorAxis ⊆ W := by
    rintro _ ⟨t,_,rfl⟩
    have nt : ‖tangent t‖ = 1 := by
      have sq : ‖tangent t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
      nlinarith [norm_nonneg (tangent t)]
    have et : toroidal (circle t) = tangent t := by
      ext i
      fin_cases i <;> simp [toroidal,winv,r2,circle,coordVec,tangent,cos_sq_add_sin_sq]
    refine ⟨⟨ax (inc t),circle_mem t⟩,by linarith [(abs_lt.mp (str t)).1,cos_le_one t],?_⟩
    have h := abs_real_inner_le_norm (tangent t) (B (circle t) - target p (circle t))
    rw [nt,one_mul] at h
    have low := (abs_lt.mp (h.trans_lt (err t))).1
    rw [inner_sub_right,axis_field hp,real_inner_smul_right,real_inner_self_eq_norm_sq,nt] at low
    rw [et]
    linarith [cos_le_one t]
  obtain ⟨r,pr,hr⟩ := mirrorAxis_compact.exists_cthickening_subset_open op sub
  exact ⟨r,pr,fun _ h => (hr h).1,fun _ h => (hr h).2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
