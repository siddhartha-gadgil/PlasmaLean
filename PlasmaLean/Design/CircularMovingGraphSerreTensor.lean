/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSerreCovariance

/-! # The four-dimensional velocity tensor and its Schur complement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
open Fields Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

abbrev Axis := Unit ⊕ Fin 3
def lift (R : ℝ) (v : Space) : Axis → ℝ := Sum.elim (fun _ => 1) (fun i => v i/R)

/-- Integrated space-time tensor with velocity scaled by R. -/
def tensor (μ : Measure Space) (R : ℝ) : Matrix Axis Axis ℝ :=
  Matrix.of fun i j => ∫ v, lift R v i * lift R v j ∂μ

def mean (μ : Measure Space) (i : Fin 3) :=
  (∫ v : Space, v i ∂μ)/μ.real univ

variable {μ : Measure Space} [IsFiniteMeasure μ] {F R : ℝ}

theorem first (h : Integrable (fun v : Space => ‖v‖^2) μ) (i : Fin 3) :
    Integrable (fun v : Space => v i) μ := by
  apply ((integrable_const (1:ℝ)).add h).mono' (by fun_prop)
  exact ae_of_all _ (fun v => (PiLp.norm_apply_le v i).trans
    (show ‖v‖ ≤ 1+‖v‖^2 by nlinarith [sq_nonneg (‖v‖-1)]))

omit [IsFiniteMeasure μ] in
theorem second (h : Integrable (fun v : Space => ‖v‖^2) μ) (i j : Fin 3) :
    Integrable (fun v : Space => v i * v j) μ := by
  apply h.mono' (by fun_prop)
  apply ae_of_all
  intro v
  rw [norm_mul,sq]
  exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j)
    (norm_nonneg _) (norm_nonneg _)

theorem centered (h : Integrable (fun v : Space => ‖v‖^2) μ) (i j : Fin 3) :
    Integrable (fun v : Space => (v i-mean μ i)*(v j-mean μ j)) μ ∧
    cov μ (mean μ) i j = (∫ v : Space, v i*v j ∂μ) -
      ((∫ v : Space, v i ∂μ)*(∫ v : Space, v j ∂μ))/μ.real univ := by
  have e (v : Space) : (v i-mean μ i)*(v j-mean μ j) =
      (v i*v j-v i*mean μ j) - (mean μ i*v j-mean μ i*mean μ j) := by ring
  have a := second h i j
  have b := (first h i).mul_const (mean μ j)
  have c := (first h j).const_mul (mean μ i)
  have d := integrable_const (μ:=μ) (mean μ i*mean μ j)
  simp only [cov,of_apply,e]
  refine ⟨(a.sub b).sub (c.sub d),?_⟩
  rw [integral_sub _ _,integral_sub a b,integral_sub c d,
    integral_mul_const,integral_const_mul,integral_const,smul_eq_mul]
  · unfold mean
    by_cases z : μ.real univ = 0
    · simp [z]
    field_simp
    ring
  · exact a.sub b
  · exact c.sub d

theorem det_tensor (h : Integrable (fun v : Space => ‖v‖^2) μ)
    (p : 0 < μ.real univ) (r : 0 < R) :
    (tensor μ R).det = μ.real univ*(cov μ (mean μ)).det/R^6 := by
  let m := μ.real univ
  have mp : 0 < m := p
  let B : Matrix Unit (Fin 3) ℝ := Matrix.of fun _ i => mean μ i/R
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => (∫ v : Space, v i*v j ∂μ)/(m*R^2)
  have eq : tensor μ R = m • fromBlocks 1 B Bᵀ D := by
    ext (i|i) (j|j)
    · cases i
      cases j
      simp [tensor,lift,integral_const,m]
    · simp [tensor,lift,B,mean,integral_div,m]
      field_simp
    · simp [tensor,lift,B,mean,integral_div,m]
      field_simp
    · simp [tensor,lift,D,div_mul_div_comm,integral_div]
      field_simp
  have e : D - Bᵀ * B = (m*R^2)⁻¹ • cov μ (mean μ) := by
    ext i j
    simp [D,B,Matrix.mul_apply,(centered h i j).2]
    unfold mean m
    field_simp
  rw [eq,det_smul,det_fromBlocks_one₁₁,e,det_smul]
  simp only [Axis,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  unfold m
  field_simp

/-- A bounded density forces a determinant lower bound, without a lower
bound on any individual directional variance. -/
theorem tensor_lower (h : Integrable (fun v : Space => ‖v‖^2) μ)
    (cap : Cap μ F) (pf : 0 < F) (r : 0 < R) :
    (μ.real univ)^6/(55296*R^6*F^2) ≤ (tensor μ R).det := by
  rcases (measureReal_nonneg (μ:=μ) (s:=univ)).eq_or_lt with e|p
  · have z : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp e.symm |>.resolve_right (measure_ne_top _ _))
    have t : tensor μ R = 0 := by ext; simp [tensor,z]
    rw [t,det_zero]
    simp [e.symm]
  have d := covariance_det cap p (m:=mean μ) (fun i j => (centered h i j).1)
  rw [det_tensor h p r]
  field_simp
  linarith [mul_le_mul_of_nonneg_left d p.le]

theorem cap_density {f : Space → ℝ} (pf : 0 < F)
    (bound : ∀ᵐ v ∂volume, f v ≤ F) :
    Cap (volume.withDensity (fun v => ENNReal.ofReal (f v))) F := by
  intro A ma fa
  have e : (∫⁻ v in A, ENNReal.ofReal (f v)) ≤ ENNReal.ofReal F * volume A := by
    have a : ∀ᵐ v ∂volume.restrict A, ENNReal.ofReal (f v) ≤ ENNReal.ofReal F :=
      ae_restrict_of_ae (bound.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
    apply (lintegral_mono_ae (g:=fun _ => ENNReal.ofReal F) a).trans
    simp
  rw [measureReal_def,withDensity_apply _ ma]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal pf.le,measureReal_def] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fa) e

theorem compact_speed (cap : Cap μ F) (pf : 0 < F) (r : 0 < R)
    (V : ℝ) (hv : ∀ᵐ v ∂μ, ‖v‖ ≤ V) :
    (μ.real univ)^6/(55296*R^6*F^2) ≤ (tensor μ R).det := by
  apply tensor_lower _ cap pf r
  apply (integrable_const (V^2)).mono' (by fun_prop)
  filter_upwards [hv] with v h
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
