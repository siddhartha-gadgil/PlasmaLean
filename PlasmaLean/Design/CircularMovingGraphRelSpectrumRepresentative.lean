/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumCurry

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

theorem path_representative {w : ℝ → Total} (c : Continuous w) (T : ℝ) (i : Fin 6) :
    ∃ F : XP → ℝ, Measurable F ∧ Integrable F volume ∧ Represents T i w F := by
  let : IsSeparable ν := instIsSeparableOfCountablyGeneratedOfSFinite ν
  have I : Integrable ((Ioc 0 T).indicator w) volume :=
    (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  let e := TimeFiber.curry (μ:=ν) ENNReal.one_ne_top
  let g := e.symm (I.toL1 _)
  let F := fun z : XP => g (z.1.fst,z.1.snd,i,z.2)
  have ml := (WithLp.volume_preserving_ofLp ℝ Space).measurable
  have J : Measurable F := (Lp.stronglyMeasurable g).measurable.comp
    ((ml.comp measurable_fst).fst.prodMk ((ml.comp measurable_fst).snd.prodMk
      (measurable_const.prodMk measurable_snd)))
  refine ⟨F,J,?_,?_⟩
  · have j := (measurePreserving_prodAssoc (volume : Measure ℝ) volume Species.μ
      (β:=Space)).integrable_comp_of_integrable (L1.integrable_coeFn g)
    rw [← Measure.volume_eq_prod] at j
    have k := ((WithLp.volume_preserving_ofLp ℝ Space).prod
      (Measure.measurePreserving_swap (μ:=(volume : Measure Space)) (ν:=(Measure.count :
        Measure (Fin 6))))).integrable_comp_of_integrable j
    have b := (measurePreserving_prodAssoc _ _ _).integrable_comp_of_integrable k
    rw [Measure.volume_eq_prod]
    exact Measure.ae_count_iff.mp b.prod_left_ae i
  filter_upwards [ae_restrict_of_ae (TimeFiber.curry_ae ENNReal.one_ne_top g),
    ae_restrict_of_ae I.coeFn_toL1,ae_restrict_mem measurableSet_Ioc] with t ht h₁ h₂
  change ⇑(e g t) =ᵐ[ν] _ at ht
  rw [show e g = I.toL1 _ from e.apply_symm_apply _,h₁,indicator_of_mem h₂] at ht
  filter_upwards [Measure.ae_ae_of_ae_prod ht.symm] with x hx
  exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hx) i

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
