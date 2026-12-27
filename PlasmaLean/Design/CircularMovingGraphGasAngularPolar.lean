/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFlight
public import PlasmaLean.Design.CircularMovingGraphAngularSphere

/-! # Speed-dependent rotations preserve the launch measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped RealInnerProductSpace


private abbrev ray := Ioi (0:ℝ)
private abbrev radialMeasure := Measure.volumeIoiPow (Module.finrank ℝ Space - 1)

private theorem polar_coordinates :
    MeasurePreserving (fun p : ray × Direction => (p.1 : ℝ) • (p.2 : Space))
      (radialMeasure.prod solidAngle) volume := by
  have h := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have b : MeasurePreserving (fun v : ({0}ᶜ : Set Space) => (v : Space))
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtypeVal,?_⟩
    rw [(MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simp
  exact b.comp ((h.symm (homeomorphUnitSphereProd Space).toMeasurableEquiv).comp
    Measure.measurePreserving_swap)


private theorem turn_cont (k : Turn) :
    Continuous (fun x : ℝ × Space => turn x.1 k x.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun x : ℝ × Space => (turn x.1 k x.2).ofLp)
  apply continuous_pi
  intro j
  rcases k with ⟨i,b⟩
  fin_cases i <;> cases b <;> fin_cases j <;> simp [turn] <;> fun_prop

/-- Rotate each speed shell by its own signed angle. -/
def radialTurn (β : ℝ → ℝ) (k : Turn) (x : Space) := turn (β ‖x‖) k x

/-- Measurable dependence on radius is enough for exact invariance. -/
theorem radialTurn_preserving {β : ℝ → ℝ} (h : Measurable β) (k : Turn) :
    MeasurePreserving (radialTurn β k) volume volume := by
  let R := fun r : ray => onDirections
    ((turnLinear (β r) k).toLinearIsometryEquiv rfl)
  have mr : Measurable (Function.uncurry (fun r : ray => (R r : Direction → Direction))) :=
    ((turn_cont k).measurable.comp
      ((h.comp measurable_fst.subtypeVal).prodMk measurable_snd.subtypeVal)).subtype_mk
  have a := (MeasurePreserving.id radialMeasure).skew_product
    (g := fun r => (R r : Direction → Direction)) mr
    (Filter.Eventually.of_forall fun r => (preserves_solidAngle
      ((turnLinear (β r) k).toLinearIsometryEquiv rfl)).map_eq)
  have e := polar_coordinates.comp a
  have m : Measurable (radialTurn β k) :=
    (turn_cont k).measurable.comp ((h.comp measurable_norm).prodMk measurable_id)
  refine ⟨m,?_⟩
  let F := fun p : ray × Direction => (p.1 : ℝ) • (p.2 : Space)
  have eq : radialTurn β k ∘ F =
      F ∘ (fun p : ray × Direction => (p.1,R p.1 p.2)) := by
    funext p
    simp only [Function.comp_apply,F,radialTurn,norm_smul,Real.norm_eq_abs]
    rw [abs_of_pos p.1.property,show ‖(p.2 : Space)‖ = 1 by simp,mul_one]
    exact (turnLinear (β p.1) k).map_smul _ _
  have c : MeasurePreserving F (radialMeasure.prod solidAngle) volume := polar_coordinates
  rw [← c.map_eq,Measure.map_map m c.measurable,eq,c.map_eq]
  exact e.map_eq

/-- The spatial coordinate stays fixed. -/
def turnPhase (β : ℝ → ℝ) (k : Turn) (x : PhasePoint) : PhasePoint :=
  (x.1,radialTurn β k x.2)

theorem turnPhase_preserves {β : ℝ → ℝ} {U : Set Space}
    (op : IsOpen U) (h : Measurable β) (k : Turn) :
    MeasurePreserving (turnPhase β k) (phaseVolume.restrict (launch U))
      (phaseVolume.restrict (launch U)) := by
  have a : MeasurePreserving (turnPhase β k) phaseVolume phaseVolume :=
    (MeasurePreserving.id volume).prod (radialTurn_preserving h k)
  exact a.restrict_preimage (measurable_fst op.measurableSet)

theorem turnPhase_integral {β : ℝ → ℝ} {U : Set Space}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (op : IsOpen U) (h : Measurable β) (k : Turn)
    {f : PhasePoint → E} (i : IntegrableOn f (launch U) phaseVolume) :
    (∫ x in launch U, f (turnPhase β k x) ∂phaseVolume) =
      ∫ x in launch U, f x ∂phaseVolume := by
  have p := turnPhase_preserves op h k
  have a := i.aestronglyMeasurable
  have b := integral_map p.measurable.aemeasurable (f := f) (by rw [p.map_eq]; exact a)
  rw [p.map_eq] at b
  exact b.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
