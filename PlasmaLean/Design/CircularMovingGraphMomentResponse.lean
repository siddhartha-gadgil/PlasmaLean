/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphFreeSplit

/-! # Continuous charge response for an integrable initial density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


namespace ModalFlow

variable (F : ModalFlow B ψ m q) {f : PhasePoint → ℝ} {R : ℝ}

/-- The field response depends only on the transported density.
Regularity at a voltage is required almost everywhere for that voltage alone. -/
theorem moment_response (op : IsOpen U) (wall : GrazingWall U)
    (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (ph : 0 ≤ h) (i : IntegrableOn f (launch U) phaseVolume) :
    Continuous (fun z => chargeMoment ψ U q (F.survivors z U h f)) ∧
      ∀ z, ‖chargeMoment ψ U q (F.survivors z U h f)‖ ≤
        ∫ x in launch U, ‖f x * q‖ * |R| ∂phaseVolume := by
  let P (x : PhasePoint) (z : V) (t : ℝ) := (F.run z t x).1
  let μ := phaseVolume.restrict (launch U)
  have iq : Integrable (fun x => f x * q) μ := i.mul_const q
  have eq : (fun z => chargeMoment ψ U q (F.survivors z U h f)) =
      fun z => ∫ x, (f x * q) • killedMoment U h ψ (P x) z ∂μ := by
    funext z
    rw [F.moment_survivors z op c s bd ph i]
    simp only [mul_smul]
    rfl
  simp_rw [show ∀ z, chargeMoment ψ U q (F.survivors z U h f) =
      ∫ x, (f x * q) • killedMoment U h ψ (P x) z ∂μ from fun z => congrFun eq z]

  constructor
  · refine integral_killed_continuous op ph ?_ s.continuous van bd iq ?_ ?_
    · refine .of_forall fun x => Continuous.continuousOn ?_
      exact (F.joint.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := x))))).fst
    · intro z
      have ct : Continuous (fun y : PhasePoint × ℝ => P y.1 z y.2) :=
        ((F.smooth z).continuous.comp (continuous_snd.prodMk continuous_fst)).fst
      exact (killed_measurable op ph ct.continuousOn s.continuous).aestronglyMeasurable
    · intro z
      exact F.regular z h op wall Measure.absolutelyContinuous_restrict
        (ae_restrict_mem (measurable_fst op.measurableSet))
  · intro z
    apply norm_integral_le_of_norm_le (iq.norm.mul_const |R|)
    refine .of_forall fun x => ?_
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold killedMoment
    split
    · next stay => exact (bd _ (stay h (right_mem_Icc.mpr ph))).trans (le_abs_self _)
    · simp

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
