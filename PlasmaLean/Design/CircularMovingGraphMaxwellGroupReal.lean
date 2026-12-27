/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroup

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

def bar : Fiber →L[ℝ] Fiber :=
  ({ toFun := fun v => WithLp.toLp 2 fun i => conj (v i)
     map_add' := by intros; ext; simp
     map_smul' := by intros; ext; simp [Complex.real_smul] } : Fiber →ₗ[ℝ] Fiber).toContinuousLinearMap

theorem bar_apply (v : Fiber) (i : Fin 6) : bar v i = conj (v i) := rfl

theorem bar_mode (ξ : Space) (v : Fiber) (t : ℝ) :
    bar (mode (-ξ) t v) = mode ξ t (bar v) := by
  have com (w : Fiber) : bar (symbol (-ξ) w) = symbol ξ (bar w) := by
    let c := 2 * (Real.pi : ℂ) * Complex.I
    change bar (c • block (-ξ) w) = c • block ξ (bar w)
    ext i
    fin_cases i <;> simp [bar_apply,block,c,map_ofNat] <;> ring
  let f (s : ℝ) := bar (mode (-ξ) s v) - mode ξ s (bar v)
  have d (s : ℝ) : HasDerivAt f (symbol ξ (f s)) s := by
    unfold f
    rw [map_sub,← com]
    exact (bar.hasFDerivAt.comp_hasDerivAt s (mode_deriv (-ξ) v s)).sub (mode_deriv ξ _ s)
  have h (s) := (d s).inner ℂ (d s)
  simp only [add_comm (inner ℂ (f _) _),skew] at h
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  have z : f 0 = 0 := by simp [f,mode_zero]
  rw [z,inner_zero_right, inner_self_eq_zero] at e
  exact sub_eq_zero.mp e

def conjugate : State →L[ℝ] State := bar.compLpL 2 volume
def reflect : State → State := Lp.compMeasurePreserving _ (Measure.measurePreserving_neg volume)

theorem bar_transform (φ : Test) (ξ : Space) :
    𝓕 (SchwartzMap.postcompCLM bar φ) ξ = bar (𝓕 φ (-ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← bar.integral_comp_comm ((Real.fourierIntegral_convergent_iff (-ξ)).mpr φ.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.postcompCLM_apply,Circle.smul_def,Circle.smul_def]
  ext i
  simp [bar_apply,inner_neg_right]

theorem conj_reflect_ae (u : State) :
    ∀ᵐ ξ, conjugate (reflect u) ξ = bar (u (-ξ)) := by
  filter_upwards [bar.coeFn_compLp (reflect u),
    Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)] with ξ a b
  exact a.trans (congrArg bar b)

theorem transform_conj (u : State) :
    fourier (conjugate u) = conjugate (reflect (fourier u)) := by
  have cr : Continuous reflect :=
    (Lp.isometry_compMeasurePreserving (Measure.measurePreserving_neg volume)).continuous
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure Space))
      (F := Fiber) (p := 2) ENNReal.ofNat_ne_top).equalizer
      (fourier.continuous.comp conjugate.continuous)
      (conjugate.continuous.comp (cr.comp fourier.continuous)) ?_) u
  funext φ
  let ψ := SchwartzMap.postcompCLM bar φ
  have h : conjugate (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [bar.coeFn_compLp (φ.toLp 2 volume),φ.coeFn_toLp (p:=2) (by norm_num),
      ψ.coeFn_toLp (p:=2) (by norm_num)] with x a b c
    exact (a.trans (congrArg bar b)).trans c.symm
  change 𝓕 (conjugate (φ.toLp 2 volume)) = conjugate (reflect (𝓕 (φ.toLp 2 volume)))
  rw [h,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [conj_reflect_ae ((𝓕 φ).toLp 2 volume),
    (𝓕 ψ).coeFn_toLp (p:=2) (by norm_num),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (show ∀ᵐ ξ, ((𝓕 φ).toLp 2 volume) ξ = 𝓕 φ ξ from (𝓕 φ).coeFn_toLp (p:=2) (by norm_num) volume)] with ξ a b c
  exact b.trans ((bar_transform φ ξ).trans ((congrArg bar c.symm).trans a.symm))

theorem free_conj (u : State) (t : ℝ) :
    conjugate (free t u) = free t (conjugate u) := by
  apply fourier.injective
  rw [transform_conj,free_spec,free_spec,transform_conj]
  apply Lp.ext
  filter_upwards [conj_reflect_ae (act t (fourier u)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (act_ae t (fourier u)),
    act_ae t (conjugate (reflect (fourier u))),conj_reflect_ae (fourier u)] with ξ a b c d
  rw [a,c,d]
  exact (congrArg bar b).trans (bar_mode ξ _ t)

def RealState (u : State) := ∀ᵐ x, ∀ i, (u x i).im = 0

theorem real_iff (u : State) : RealState u ↔ conjugate u = u := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [bar.coeFn_compLp u,h] with x a b
    exact a.trans (by ext i; apply Complex.ext <;> simp [bar_apply,b])
  · intro h
    have e : ∀ᵐ x, conjugate u x = bar (u x) := bar.coeFn_compLp u
    rw [h] at e
    filter_upwards [e] with x a i
    have r := congrArg (fun v : Fiber => (v i).im) a
    simp only [bar_apply,Complex.conj_im] at r
    linarith

theorem free_real {u : State} (h : RealState u) (t : ℝ) : RealState (free t u) := by
  rw [real_iff,free_conj,(real_iff u).mp h]

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
