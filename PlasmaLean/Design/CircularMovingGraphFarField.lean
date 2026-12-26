/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSegmentCorrection
public import PlasmaLean.Design.CircularMovingGraphWeakHarmonic
public import PlasmaLean.Design.CircularMovingGraphClassical

/-! # Restriction of finite energy gradients and the exterior equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

private theorem test_energy (S : Set Space) (u : potentials) :
    ‖testMap S u‖^2 = ∫ y in S, ‖gradient u.val y‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(testVector S u).val,(testVector S u).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae S u] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem restrict_gradient {S : Set Space} (sub : S ⊆ U) (v : gradientSpace U) :
    ∃ w : gradientSpace S, w.val =ᵐ[volume.restrict S] v.val := by
  let T : gradientSpace U →L[ℝ] gradientSpace S := (testMap S).extendOfNorm (testMap U)
  have bound : ∃ C : ℝ, ∀ u, ‖testMap S u‖ ≤ C * ‖testMap U u‖ := by
    refine ⟨1,fun u => ?_⟩
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [test_energy,test_energy]
    have m := test_gradient_mem U (test_regularity u).1 (test_regularity u).2
    exact setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm
      m.aestronglyMeasurable).mp m) (.of_forall fun _ => sq_nonneg _) (.of_forall sub)
  have test (u : potentials) : T (testMap U u) = testMap S u := by
    unfold T
    rw [LinearMap.extendOfNorm_eq (testMap_dense U) bound]
  refine ⟨T v,?_⟩
  obtain ⟨z,hz,hv⟩ := mem_closure_iff_seq_limit.mp (testMap_dense U v)
  choose u hu using hz
  have a := (continuous_subtype_val.tendsto v).comp hv
  obtain ⟨m,hm,am⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  have b := (continuous_subtype_val.tendsto (T v)).comp
    ((T.continuous.tendsto v).comp (hv.comp hm.tendsto_atTop))
  obtain ⟨n,hn,bn⟩ := (tendstoInMeasure_of_tendsto_Lp b).exists_seq_tendsto_ae
  have e (j : ℕ) : (T (z j)).val =ᵐ[volume.restrict S] (z j).val := by
    rw [← hu j,test]
    exact (testVector_ae S _).trans (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset sub
      (testVector_ae U (u j))))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub am,bn,ae_all_iff.mpr e]
    with y hx hy he
  exact tendsto_nhds_unique hy ((hx.comp hn.tendsto_atTop).congr'
    (.of_forall fun j => (he (m (n j))).symm))

theorem far_field {S : Set Space} (sub : S ⊆ U) (off : S ⊆ Lᶜ)
    (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    {t : X} {v : gradientSpace U} (sol : WeakCorrection D U B t v) :
    ∃ w : gradientSpace S, (w.val =ᵐ[volume.restrict S] v.val) ∧
      WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) w := by
  obtain ⟨w,eq⟩ := restrict_gradient sub v
  refine ⟨w,eq,?_⟩
  intro ψ c k sp
  let u : potentials := ⟨ψ,c,k⟩
  have z (x) (hx : x ∉ S) : gradient ψ x = 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp (mt (@sp x) hx)
    simp [_root_.gradient,h.fderiv_eq,Pi.zero_def]
  have a : (∫ x in U, ⟪gradient ψ x,v.val x⟫) = 0 := by
    refine Eq.trans ?_ ((sol (testVector U u)).trans ?_)
    · apply integral_congr_ae
      filter_upwards [testVector_ae U u] with x hx
      rw [hx,real_inner_comm]
      by_cases m : x ∈ S
      · rw [metric_off D cp fix t x (off m)]
        rfl
      · simp [u,z x m]
    · apply integral_eq_zero_of_ae
      filter_upwards [testVector_ae U u] with x hx
      rw [hx]
      by_cases m : x ∈ S
      · simp [metric_off D cp fix t x (off m)]
      · simp [u,z x m]
  simp only [ContinuousLinearMap.id_apply,mul_zero,integral_zero,neg_zero]
  trans ∫ x in S, ⟪gradient ψ x,v.val x⟫
  · apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  · refine Eq.trans ?_ a
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (f := fun x => ⟪gradient ψ x,v.val x⟫) (fun x hx => by rw [z x hx,inner_zero_left]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun x hx => by rw [z x (mt (@sub x) hx),inner_zero_left])]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
