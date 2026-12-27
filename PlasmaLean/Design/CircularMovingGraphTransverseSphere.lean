/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverseFubini

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- The azimuth is normalized to one turn. Its factor 2π is absorbed
in the constant of the retarded inequality. -/
abbrev rayMeasure (t : ℝ) :=
  (volume.restrict (Ioo 0 t)).prod
    ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))

abbrev Ray := ℝ × ℝ × ℝ

def transverse (u a : ℝ) : Tangent :=
  √(1-u^2) • !₂[cos (2*π*a),sin (2*π*a)]

def shift (t : ℝ) (p : Ray) : Tangent := (t-p.1) • transverse p.2.1 p.2.2

def slice (t z : ℝ) (p : Ray) : ℝ × ℝ := (p.1,z+(t-p.1)*p.2.1)

theorem shift_meas (t : ℝ) : Measurable (shift t) := by
  have c : Continuous (shift t) := by
    unfold shift transverse
    have c : Continuous (fun p : Ray => ![cos (2*π*p.2.2),sin (2*π*p.2.2)]) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have d := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp c
    exact (show Continuous (fun p : Ray => t-p.1) by fun_prop).smul
      ((show Continuous (fun p : Ray => √(1-p.2.1^2)) by fun_prop).smul d)
  exact c.measurable

theorem transverse_le (u a : ℝ) : ‖transverse u a‖ ≤ 1 := by
  have e : ‖(!₂[cos (2*π*a),sin (2*π*a)] : Tangent)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.cos_sq_add_sin_sq]
  rw [transverse,norm_smul,e,mul_one,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith⟩

theorem shift_le {t T : ℝ} (h : t ≤ T) : ∀ᵐ p ∂rayMeasure t, ‖shift t p‖ ≤ T := by
  have a : ∀ᵐ p ∂rayMeasure t, p.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [a] with p hp
  rw [shift,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hp.2)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hp.2.le)
    (transverse_le _ _)).trans (by linarith [hp.1])

def retarded (f : Box) (t z : ℝ) (x : Tangent) :=
  ∫ p, f.val (slice t z p).1 (slice t z p).2 (x+shift t p) ∂rayMeasure t

def circle (f : Box) (t z s : ℝ) :=
  ∫ u in (-1:ℝ)..1, f.column s (z+(t-s)*u)

theorem sphere (f : Box) (t z : ℝ) :
    IntegrableOn (circle f t z) (Ioo 0 t) ∧
    (∫ p, f.column (slice t z p).1 (slice t z p).2 ∂rayMeasure t) =
      ∫ s in Ioo 0 t, circle f t z s := by
  have m : Measurable (slice t z) := by unfold slice; fun_prop
  have i := f.col_integrable m (μ := rayMeasure t)
  have e (s : ℝ) :
      (∫ p, f.column s (z+(t-s)*p.1) ∂((volume.restrict (Ioc (-1:ℝ) 1)).prod
        (volume.restrict (Ioc (0:ℝ) 1)))) = circle f t z s := by
    have m' : Measurable (fun p : ℝ × ℝ => (s,z+(t-s)*p.1)) := by fun_prop
    rw [integral_prod _ (f.col_integrable m'),circle,intervalIntegral.integral_of_le (by norm_num)]
    simp [Real.volume_real_Ioc]
  rw [integral_prod _ i]
  rw [← funext e]
  exact ⟨i.integral_prod_left,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
