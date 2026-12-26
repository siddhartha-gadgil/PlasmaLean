/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalRecover

/-! # Integrability on compact physical windows -/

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

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {C Ω : Set Space} (h : RegularMove Ψ) (mu : MeasurableSet U)
    (reg : LocalRegular C (interior K) B) (cl : IsClosed C) (sub : U ⊆ C)
    (fix : ∀ x, x ∉ interior K → Ψ x = x)
    (op : IsOpen Ω) (cp : IsCompact (closure Ω)) (inc : closure Ω ⊆ interior K)

include h mu reg cl sub fix op cp inc

/-- Change variables on a compact physical window. Only local regularity of
the reference field on the original side of the interface is required. -/
theorem RegularMove.window_memLp (v : gradientSpace U) :
    MemLp (transported Ψ (B + v.val)) 2 (volume.restrict (Ψ '' U ∩ Ω)) := by
  let S := U ∩ Ψ ⁻¹' Ω
  let W := Ψ.symm '' closure Ω
  have ms : MeasurableSet S := mu.inter (op.measurableSet.preimage Ψ.continuous.measurable)
  have cw : IsCompact W := cp.image Ψ.symm.continuous
  have sw : S ⊆ W := fun x hx => ⟨Ψ x,subset_closure hx.2,Ψ.symm_apply_apply x⟩
  have wk : W ⊆ interior K := by
    rintro _ ⟨y,hy,rfl⟩
    by_contra bad
    have e := fix _ bad
    rw [Ψ.apply_symm_apply] at e
    exact bad (e ▸ inc hy)
  obtain ⟨Y,cy,ky,ey⟩ := (reg.mono wk).extend cl cw
  have mem : MemLp (B + ⇑v.val) 2 (volume.restrict S) := by
    have m : MemLp Y 2 (volume.restrict S) :=
      (cy.continuous.memLp_of_hasCompactSupport (μ := volume) ky).restrict S
    refine (m.add ((Lp.memLp v.val).mono_measure
      (Measure.restrict_mono_set _ inter_subset_left))).ae_eq ?_
    filter_upwards [ae_restrict_mem ms] with x hx
    simp only [Pi.add_apply,(ey x ⟨sub hx.1,sw hx⟩).self_of_nhds]
  let T := transported Ψ (B + v.val)
  let M := fun x => (fderiv ℝ Ψ x).inverse.adjoint
  let J := fun x => |(fderiv ℝ Ψ x).det|
  have cj := h.smooth.continuous_fderiv (by norm_num)
  have cJ : Continuous J := (ContinuousLinearMap.continuous_det.comp cj).abs
  have cM : Continuous M := by
    have ci : Continuous (fun x => (fderiv ℝ Ψ x).inverse) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((h.invert x).contDiffAt_map_inverse (n := 1)).continuousAt.comp cj.continuousAt
    exact ContinuousLinearMap.adjoint.continuous.comp ci
  obtain ⟨A,ha⟩ := cw.exists_bound_of_continuousOn cM.continuousOn
  obtain ⟨D,hd⟩ := cw.exists_bound_of_continuousOn cJ.continuousOn
  have mt : MemLp (fun x => T (Ψ x)) 2 (volume.restrict S) := by
    simp only [T,transported,Homeomorph.symm_apply_apply]
    have ct : Continuous (fun p : Space × Space => M p.1 p.2) :=
      (cM.comp continuous_fst).clm_apply continuous_snd
    refine MemLp.of_le_mul (c := A) mem (ct.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk mem.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem ms] with x hx
    exact ((M x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha x (sw hx)) (norm_nonneg _))
  have mJ : ∀ᵐ x ∂volume.restrict S, ‖J x‖ ≤ D :=
    (ae_restrict_mem ms).mono fun x hx => hd x (sw hx)
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono sw).trans_lt cw.measure_lt_top).ne
  have der (x) (_ : x ∈ S) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) S x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [← image_inter_preimage]
  have it : IntegrableOn T (Ψ '' S) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms der Ψ.injective.injOn T).mpr
      ((mt.integrable (by norm_num)).bdd_smul D cJ.aestronglyMeasurable mJ)
  apply (memLp_two_iff_integrable_sq_norm it.aestronglyMeasurable).mpr
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms der Ψ.injective.injOn
    (fun y => ‖T y‖^2)).mpr
      (((memLp_two_iff_integrable_sq_norm mt.aestronglyMeasurable).mp mt).bdd_smul D
        cJ.aestronglyMeasurable mJ)

/-- The full transported field is integrable on each protected physical window. -/
theorem RegularMove.window_integrable (v : gradientSpace U) :
    IntegrableOn (transported Ψ (B + v.val)) (Ψ '' U ∩ Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ψ '' U ∩ Ω)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono
      ((inter_subset_right : Ψ '' U ∩ Ω ⊆ Ω).trans subset_closure)).trans_lt cp.measure_lt_top).ne
  exact (h.window_memLp mu reg cl sub fix op cp inc v).integrable (by norm_num)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
