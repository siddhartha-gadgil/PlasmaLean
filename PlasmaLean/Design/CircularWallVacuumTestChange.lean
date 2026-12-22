/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaTestRate
public import PlasmaLean.Design.CircularWallVacuumTestRate

/-! # Matching the forward and inverse first variations of a vacuum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem SmoothPath.reference_eq {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ)
    {U : Set Space} {Y : Space → Space} (vac : VacuumField U Y) (x : Space) (hx : x ∈ U) :
    referenceRate Φ Y x = deriv (fun t => fieldPath Φ Y t x) 0 := by
  let A := fun s => fderiv ℝ (Φ s) x
  let R := fun s => (Y - pushField (Φ s).symm Y) x
  let Z := fun s => fieldPath Φ Y s x
  let J := fun s => jacPath Φ s x
  have eq : (fun s => A s (R s)) = J • Z := by
    funext s
    have inv : ContDiff ℝ 1 (Φ s).symm :=
      (h.backward.comp (f := fun y : Space => (s,y)) (by fun_prop)).of_le (by norm_num)
    have pi := push_inverse (Φ s).symm inv (h.reg s) Y
    rw [Homeomorph.symm_symm] at pi
    have law (B : Space → Space) : J s • pushField (Φ s) B (Φ s x) = A s (B x) :=
      push_law B (D := univ) (fun z _ => h.nz s z) x (mem_univ _)
    change A s (R s) = J s • Z s
    simp only [R,Pi.sub_apply,map_sub,Z,fieldPath,smul_sub,← law,pi]
  have ca : ContDiff ℝ 1 A := h.forward.fderiv (contDiff_const (c := x)) (by norm_num)
  obtain ⟨cr,zero⟩ := inverse_discrepancy vac (Subset.refl U) Φ h.start h.forward h.backward
  obtain ⟨cj,cz⟩ := h.rates vac x hx
  have ct : ContDiffAt ℝ 1 (fun t : ℝ => (t,x)) 0 := by fun_prop
  have dr : DifferentiableAt ℝ R 0 :=
    ((cr x hx).comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
  have dj : DifferentiableAt ℝ J 0 :=
    (cj.comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
  have dz : DifferentiableAt ℝ Z 0 :=
    (cz.comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
  have d := (ca.differentiable one_ne_zero 0).hasDerivAt.clm_apply dr.hasDerivAt
  rw [eq] at d
  have e := d.unique (dj.hasDerivAt.smul dz.hasDerivAt)
  have a0 : A 0 = ContinuousLinearMap.id ℝ Space := by
    unfold A
    rw [show ⇑(Φ 0) = id from funext h.start,fderiv_id]
  rw [show R 0 = 0 from zero x hx, map_zero,zero_add,a0,ContinuousLinearMap.id_apply,
    show J 0 = 1 from (h.initial Y x).1,show Z 0 = 0 from (h.initial Y x).2,
    smul_zero,add_zero,one_smul] at e
  exact e

theorem SmoothPath.vacuum_test_change {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space}
    (h : SmoothPath Φ) (cp : IsCompact D) {Y : Space → Space} (vac : VacuumField U Y)
    (sub : D ⊆ U) {b v : ShellL2 D} (rate : ⇑b =ᵐ[volume.restrict D] referenceRate Φ Y)
    (proj : ShellProjection D b v) {F : Space → Space} (test : ClosedTest D F) :
    Tendsto (fun s => (∫ x in D, jacPath Φ s x * inner ℝ (fieldPath Φ Y s x) (F (Φ s x)))/s)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x in D, inner ℝ (v x) (F x))) := by
  have lim := plasma_test_rate h cp.measurableSet cp.closure vac
    (by rwa [cp.isClosed.closure_eq]) (F := F) (by rwa [cp.isClosed.closure_eq])
  rw [(null_iff cp b v).mp proj.residual F test]
  convert lim using 2
  apply integral_congr_ae
  filter_upwards [rate,ae_restrict_mem cp.measurableSet] with x e hx
  rw [e,h.reference_eq vac x (sub hx)]

end Persist

end PlasmaLean.Circular.Construction.Flow
