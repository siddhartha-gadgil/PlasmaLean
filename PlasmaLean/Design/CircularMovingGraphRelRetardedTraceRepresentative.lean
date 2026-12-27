/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedLight
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumCurry
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceLaw

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

abbrev Combined := Base × Species.Momentum
abbrev full : Measure Combined := (volume : Measure Base).prod Species.μ

theorem representative (c : Continuous Y) (T : ℝ) :
    ∃ f : Combined → ℝ, Measurable f ∧ Integrable f full ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ y, ∀ᵐ z ∂Species.μ,
        f ((y,s),z) = slice (Y s) y z := by
  let : IsSeparable ν := instIsSeparableOfCountablyGeneratedOfSFinite ν
  have i : Integrable ((Ioc 0 T).indicator Y) volume :=
    (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  let e := TimeFiber.curry (μ:=ν) ENNReal.one_ne_top
  let g := e.symm (i.toL1 _)
  let σ := fun z : Combined => (z.1.2,z.1.1,z.2)
  have h : MeasurePreserving σ full ((volume : Measure ℝ).prod ν) := by
    unfold full
    rw [Measure.volume_eq_prod Space ℝ]
    exact (measurePreserving_prodAssoc _ _ Species.μ).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
  refine ⟨g ∘ σ,(Lp.stronglyMeasurable g).measurable.comp h.measurable,
    h.integrable_comp_of_integrable (L1.integrable_coeFn g),?_⟩
  filter_upwards [ae_restrict_of_ae (TimeFiber.curry_ae ENNReal.one_ne_top g),
    ae_restrict_of_ae i.coeFn_toL1,ae_restrict_mem measurableSet_Ioc] with t ht h₁ h₂
  change ⇑(e g t) =ᵐ[ν] _ at ht
  rw [show e g = i.toL1 _ from e.apply_symm_apply _,h₁,indicator_of_mem h₂] at ht
  exact Measure.ae_ae_of_ae_prod ht.symm

theorem ae_roll {P : Base → Prop} (g : ∀ᵐ v, P v) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x, P (x,t) := by
  rw [Measure.volume_eq_prod] at g
  exact ae_restrict_of_ae (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae g))

theorem weight_bounded (c : ∀ i, ContDiff ℝ 1 (w i)) (k : ∀ i, HasCompactSupport (w i)) :
    Continuous (mass w) ∧ ∃ W : ℝ, ∀ z, ‖mass w z‖ ≤ W := by
  choose C h using fun i => (k i).exists_bound_of_continuous (c i).continuous
  exact ⟨continuous_prod_of_discrete_left.mpr fun i => (c i).continuous,‖C‖,
    fun z => (h _ _).trans ((le_abs_self _).trans (norm_le_pi_norm C z.1))⟩

def speed (m : Fin 6 → ℝ) (z : Species.Momentum) := V (m z.1) z.2

theorem speed_bounded (pm : ∀ i, 0 < m i) : Continuous (speed m) ∧ ∀ z, ‖speed m z‖ ≤ 1 :=
  ⟨continuous_prod_of_discrete_left.mpr fun i => (Average.V_smooth (pm i)).continuous,
    fun z => (Retarded.sublight (pm z.1) z.2).le⟩

def drift (m q : Fin 6 → ℝ) (D H : Flight.Field) (w : Fin 6 → Space → ℝ) (u : Combined) :=
  kick m q D H w u.1.2 (u.1.1,u.2)

theorem drift_bounded (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (D H : Flight.Field) (c : ∀ i, ContDiff ℝ 1 (w i)) (k : ∀ i, HasCompactSupport (w i)) :
    Continuous (drift m q D H w) ∧ ∃ W : ℝ, ∀ z, ‖drift m q D H w z‖ ≤ W := by
  have ds : Continuous (fun y : Species.Momentum => fderiv ℝ (w y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (c i).continuous_fderiv one_ne_zero
  obtain ⟨cs,l⟩ := speed_bounded pm
  have cq : Continuous q := continuous_of_discreteTopology
  have e := D.cont.comp (show Continuous (fun z : Combined => (z.1.2,z.1.1)) by fun_prop)
  have b := H.cont.comp (show Continuous (fun z : Combined => (z.1.2,z.1.1)) by fun_prop)
  refine ⟨(ds.comp continuous_snd).clm_apply ((cq.comp continuous_snd.fst).smul
    (e.add (continuous_cross.comp ((cs.comp continuous_snd).prodMk b)))),?_⟩
  choose C h using fun i => ((k i).fderiv ℝ).exists_bound_of_continuous
    ((c i).continuous_fderiv one_ne_zero)
  refine ⟨‖C‖ * (‖q‖ * (D.bound + H.bound)),fun z => ?_⟩
  refine ((fderiv ℝ (w z.2.1) z.2.2).le_opNorm _).trans (mul_le_mul
    ((h _ _).trans ((le_abs_self _).trans (norm_le_pi_norm C z.2.1))) ?_ (norm_nonneg _) (norm_nonneg _))
  simp only [Flight.force,norm_smul]
  exact mul_le_mul (norm_le_pi_norm _ _) ((norm_add_le _ _).trans
    (add_le_add (D.size _ _) ((norm_cross_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (l z.2)).trans (H.size _ _)))))
    (norm_nonneg _) (norm_nonneg _)

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
