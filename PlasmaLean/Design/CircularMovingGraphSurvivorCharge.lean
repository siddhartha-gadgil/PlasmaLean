/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphChargedSplit

/-! # The terminal modal charge is the charge of the transported survivors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


variable {f : PhasePoint → ℝ} {R : ℝ}

def chargeMoment (ψ : Space → V) (U : Set Space) (q : ℝ) (f : PhasePoint → ℝ) :=
  ∫ x in launch U, f x • (q • ψ x.1) ∂phaseVolume

def free (T b m : ℝ) (U : Set Space) (f : PhasePoint → ℝ) :=
  ∫ x in launch U, thermal T b m (f x) x.2 ∂phaseVolume

def chargeCost (ψ : Space → V) (z : V) (q : ℝ) (f : PhasePoint → ℝ) (x : PhasePoint) :=
  f x * ⟪z,q • ψ x.1⟫

omit [FiniteDimensional ℝ V] in
theorem charge_integrable (op : IsOpen U) (s : Continuous ψ)
    (bd : ∀ x ∈ U, ‖ψ x‖ ≤ R) (q : ℝ) (i : IntegrableOn f (launch U) phaseVolume) :
    IntegrableOn (fun x => f x • (q • ψ x.1)) (launch U) phaseVolume := by
  have c : Continuous (fun x : PhasePoint => q • ψ x.1) := continuous_const.smul (s.comp continuous_fst)
  have mu : MeasurableSet (launch U) := measurable_fst op.measurableSet
  refine (i.norm.mul_const (‖q‖ * R)).mono'
    (i.aestronglyMeasurable.smul c.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem mu] with x hx
  rw [norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bd x.1 hx) (norm_nonneg _))
    (norm_nonneg _)

theorem charge_integral (op : IsOpen U) (s : Continuous ψ)
    (bd : ∀ x ∈ U, ‖ψ x‖ ≤ R) (q : ℝ) (z : V)
    (i : IntegrableOn f (launch U) phaseVolume) :
    IntegrableOn (chargeCost ψ z q f) (launch U) phaseVolume ∧
    (∫ x in launch U, chargeCost ψ z q f x ∂phaseVolume) = ⟪z,chargeMoment ψ U q f⟫ := by
  have iq := charge_integrable op s bd q i
  have eq : chargeCost ψ z q f = fun x => innerSL ℝ z (f x • (q • ψ x.1)) := by
    funext x
    rw [innerSL_apply_apply,real_inner_smul_right]
    rfl
  rw [eq]
  exact ⟨(innerSL ℝ z).integrable_comp iq, (innerSL ℝ z).integral_comp_comm iq⟩

namespace ModalFlow
variable (F : ModalFlow B ψ m q) (z : V)

def finalBasis (U : Set Space) (h : ℝ) (x : PhasePoint) :=
  killedMoment U h ψ (fun y t => (F.run y t x).1) z

theorem moment_survivors (op : IsOpen U) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (bd : ∀ x ∈ U, ‖ψ x‖ ≤ R) (ph : 0 ≤ h)
    (i : IntegrableOn f (launch U) phaseVolume) :
    chargeMoment ψ U q (F.survivors z U h f) =
      ∫ x in launch U, f x • (q • F.finalBasis z U h x) ∂phaseVolume := by
  let r := fun x : PhasePoint => F.survivors z U h f x • (q • ψ x.1)
  let g := fun x : PhasePoint => f x • (q • ψ (F.run z h x).1)
  have ct : Continuous (fun x : PhasePoint => q • ψ (F.run z h x).1) :=
    continuous_const.smul (s.continuous.comp
      ((F.smooth z).continuous.comp (continuous_const.prodMk continuous_id)).fst)

  have ms := (F.open_stays z op h).measurableSet
  have ig : IntegrableOn g (F.stays z U h) phaseVolume := by
    have j := i.mono_set (F.stays_launch z ph)
    refine (j.norm.mul_const (‖q‖ * R)).mono'
      (j.aestronglyMeasurable.smul ct.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem ms] with x hx
    unfold g
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (bd _ (hx h (right_mem_Icc.mpr ph))) (norm_nonneg _)) (norm_nonneg _)
  have e (x : PhasePoint) : r (F.run z h x) = (F.stays z U h).indicator g x := by
    unfold r
    rw [F.survivors_run]
    by_cases ok : x ∈ F.stays z U h
    · rw [indicator_of_mem ok,indicator_of_mem ok]
    rw [indicator_of_notMem ok,indicator_of_notMem ok,zero_smul]
  have step := (F.survivor_transport z c s op ig e).2
  have r0 (x : PhasePoint) (hx : x ∉ launch U) : r x = 0 := by
    simp only [r,F.survivors_support z f ph hx,zero_smul]
  have ke : (fun x => f x • (q • F.finalBasis z U h x)) = (F.stays z U h).indicator g := by
    funext x
    by_cases ok : x ∈ F.stays z U h
    · rw [indicator_of_mem ok]
      unfold finalBasis killedMoment
      erw [ite_eq_left ok]
    rw [indicator_of_notMem ok]
    unfold finalBasis killedMoment
    erw [ite_eq_right ok,smul_zero,smul_zero]
  unfold chargeMoment
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero r0,step,ke,
    setIntegral_indicator ms,inter_eq_self_of_subset_right (F.stays_launch z ph)]

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
