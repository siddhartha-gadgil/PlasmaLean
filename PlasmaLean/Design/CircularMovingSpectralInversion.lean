/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralRecovery

/-! # Inversion of the normalized Fourier coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Fields Real MeasureTheory CoilControl CoilControl.SmoothBoundary

private theorem zero_of_cost {h : AnglePoint → ℝ} (c : Continuous h) (p : Periodic h)
    (hz : faceCost (fun q => (h q : ℂ)) = 0) : h = 0 := by
  have cs : Continuous (fun q => h q ^ 2) := c.pow 2
  have z : (∫ q, h q ^ 2 ∂cellMeasure) = 0 := by
    have hc := cell_faceMean (Complex.continuous_ofReal.comp cs)
    simp only [faceCost,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hz
    simpa only [Function.comp_def,Complex.ofReal_re,hz,mul_zero,cell_eq cs] using hc
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun q => sq_nonneg (h q)) (cell_integrable cs)).mp z
  have m : cellMeasure = (volume : Measure AnglePoint).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m] at ae
  have zero := Measure.eqOn_of_ae_eq ae cs.continuousOn continuousOn_const (by
    rw [angularCell,interior_prod_eq,interior_Icc,closure_prod_eq,closure_Ioo two_pi_pos.ne])
  funext ⟨x,y⟩
  obtain ⟨u,hu,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨v,hv,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  rw [zero_add] at hu hv
  have a : Function.Periodic (fun t => h (t,y-v • (2*π))) (2*π) := fun t => p.first t _
  have b : Function.Periodic (fun t => h (x,t)) (2*π) := p.second x
  have e := (a.sub_zsmul_eq (x := x) u).trans (b.sub_zsmul_eq (x := y) v)
  exact e.symm.trans (sq_eq_zero_iff.mp (zero
    (show (x-u • (2*π),y-v • (2*π)) ∈ angularCell from
      ⟨Ico_subset_Icc_self hu,Ico_subset_Icc_self hv⟩)))

/-- Uniqueness for continuous real traces from all their signed loads. -/
theorem realLoad_unique {h g : AnglePoint → ℝ} (ch : Continuous h) (ph : Periodic h)
    (cg : Continuous g) (pg : Periodic g) (eq : realLoad h = realLoad g) : h = g := by
  have e (k : FaceMode) : loadCoeff h k = loadCoeff g k := by
    have ha := realCoeff_load h k
    rw [eq,realCoeff_load] at ha
    exact mul_left_cancel₀ (by exact_mod_cast (sq_pos_of_pos two_pi_pos).ne') ha.symm
  have p : Periodic (h-g) := by
    constructor <;> intro x y <;> simp [ph.first,pg.first,ph.second,pg.second]
  apply sub_eq_zero.mp
  apply zero_of_cost (ch.sub cg) p
  let F := fun q => ((h-g) q : ℂ)
  have cf : Continuous F := Complex.continuous_ofReal.comp (ch.sub cg)
  have z (k : FaceMode) : faceMean (F * faceWave k) = 0 := by
    have cw := (faceWave_diff k).continuous
    have t := faceMean_add (cf.mul cw) ((Complex.continuous_ofReal.comp cg).mul cw)
    have add : F * faceWave k + (Complex.ofReal ∘ g) * faceWave k =
        (Complex.ofReal ∘ h) * faceWave k := by
      funext q
      simp [F,sub_mul]
    rw [add] at t
    have l := e (-k)
    simp only [loadCoeff,faceWave_neg,starRingEnd_self_apply] at l
    exact add_right_cancel (t.symm.trans (l.trans (zero_add _).symm))
  have full := face_full cf
  simp only [z,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at full
  exact full.unique hasSum_zero

/-- A periodic trace lies in the synthesis range when its signed coefficients
are square summable after multiplication by the Sobolev weight. -/
theorem synthesis_inversion {s : ℕ} (hs : 4 ≤ s) {h : AnglePoint → ℝ}
    (ch : Continuous h) (ph : Periodic h)
    (sm : Summable (fun k : FaceMode => (R k 0 ^ s * realLoad h k)^2)) :
    ∃ x : ScalarModes, synthesis s x = h := by
  let y := fun k => R k 0 ^ s * realLoad h k
  have m : Memℓp y 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    have hsm : Summable (fun k => (y k)^2) := sm
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hsm
  let x : ScalarModes := ((2*π)^2)⁻¹ • (⟨y,m⟩ : ScalarModes)
  refine ⟨x,realLoad_unique (synthesis_continuous hs x) (synthesis_periodic x) ch ph ?_⟩
  funext k
  rw [realLoad_synthesis hs]
  change (2*π)^2 * (((2*π)^2)⁻¹ * (R k 0 ^ s * realLoad h k) / R k 0 ^ s) = _
  have pos := zero_lt_one.trans_le (one_le k 0)
  field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
