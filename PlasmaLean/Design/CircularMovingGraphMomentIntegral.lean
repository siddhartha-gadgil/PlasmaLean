/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMomentFloors
public import PlasmaLean.Design.CircularMovingGraphBackward

/-! # Local surviving moments in six-dimensional Liouville coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Filter Topology Fields MeasureTheory Liouville
open scoped ENNReal

private theorem pack_measurable : Measurable (Function.uncurry Liouville.phase) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop

/-- The Maxwellian measures in phase and split coordinates agree, for
both particle and energy weighting. -/
theorem split_preserving {β : ℝ} (en : Bool) (fin : velocityLaw β en univ ≠ ⊤) :
    MeasurePreserving (fun z => (loc z,vel z)) (ensemble (Liouville.weight β en))
      (volume.prod (velocityLaw β en)) := by
  let _ : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr fin⟩
  have mp : MeasurePreserving (fun z => (loc z,vel z)) volume (volume.prod volume) :=
    ((PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp volume_split
  refine ⟨mp.measurable,(Measure.prod_eq ?_).symm⟩
  intro s t hs ht
  rw [Measure.map_apply mp.measurable (hs.prod ht)]
  exact velocity_rectangle β en hs ht

private theorem lower_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (pos : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ pos)).le
  · rw [integral_undef hf,ENNReal.ofReal_zero]
    exact bot_le

/-- Express the lower floor for a subvolume using the original Liouville
ensemble and a spatial indicator, ready for the killed-flow duality. -/
theorem moment_integral {β δ : ℝ} {S : Set Space} {p : Phase → ℝ}
    (fl : MomentFloors β δ S (fun x v => p (Liouville.phase x v)))
    (mp : Measurable p) (bd : ∀ z, p z ∈ Icc (0:ℝ) 1) (en : Bool)
    {D : Set Space} (sub : D ⊆ S) (md : MeasurableSet D) (fd : volume D ≠ ⊤) :
    ENNReal.ofReal (1-δ) * ensemble (Liouville.weight β en) (loc ⁻¹' D) ≤
      ∫⁻ z, (loc ⁻¹' D).indicator 1 z * ENNReal.ofReal (1-p z)
        ∂ensemble (Liouville.weight β en) := by
  let ν := velocityLaw β en
  let μ := ensemble (Liouville.weight β en)
  let G := fun z => (loc z,vel z)
  let f := fun y : Space × Space => 1 - p (Liouville.phase y.1 y.2)
  have mf : Measurable f := measurable_const.sub (mp.comp pack_measurable)
  have pos (x v) : 0 ≤ f (x,v) := sub_nonneg.mpr (bd _).2
  have fin : ν univ ≠ ⊤ := (fl.total en).1
  let _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr fin⟩
  have pres : MeasurePreserving G μ (volume.prod ν) := split_preserving en fin
  have eq : G ⁻¹' (D ×ˢ univ) = loc ⁻¹' D := by ext; simp [G]
  have mass : μ (loc ⁻¹' D) = volume D * ν univ := by
    rw [← eq,pres.measure_preimage (md.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod]
  have same : (∫⁻ z, (loc ⁻¹' D).indicator 1 z * ENNReal.ofReal (1-p z) ∂μ) =
      ∫⁻ x in D, ∫⁻ v, ENNReal.ofReal (f (x,v)) ∂ν := by
    have trans := setLIntegral_map (μ := μ) (md.prod MeasurableSet.univ)
      mf.ennreal_ofReal pres.measurable
    rw [pres.map_eq,eq,setLIntegral_prod _ mf.ennreal_ofReal.aemeasurable,
      Measure.restrict_univ] at trans
    refine Eq.trans ?_ trans.symm
    rw [← lintegral_indicator (pres.measurable.fst md)]
    apply lintegral_congr
    intro z
    by_cases hx : loc z ∈ D <;> simp [indicator,G,f,hx]
  refine le_trans ?_ same.ge
  have h := ENNReal.ofReal_le_ofReal (fl.subvolume en D sub md fd).2
  change ENNReal.ofReal (volume.real D * ((1-δ) * ν.real univ)) ≤
    ENNReal.ofReal (∫ x in D, ∫ v, f (x,v) ∂ν) at h
  rw [ENNReal.ofReal_mul measureReal_nonneg,mul_comm (1-δ),
    ENNReal.ofReal_mul measureReal_nonneg,Measure.real,Measure.real,
    ENNReal.ofReal_toReal fd,ENNReal.ofReal_toReal fin,← mul_assoc,mul_comm] at h
  change ENNReal.ofReal _ * μ (loc ⁻¹' D) ≤ _
  rw [mass]
  refine h.trans ((lower_integral (fun x => integral_nonneg (pos x))).trans ?_)
  exact lintegral_mono (fun x => lower_integral (pos x))

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
