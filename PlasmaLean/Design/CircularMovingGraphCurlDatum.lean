/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRepresentative
public import PlasmaLean.Design.CircularMovingGraphNormalGraph

/-! # Eulerian weak response from the actual graph metric -/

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

variable {n : ℕ} {work : (Space → Space) → ℝ}

def CurlDatum (n : ℕ) (U : Set Space) (work : (Space → Space) → ℝ) :=
  ∃ A : Space → Space, ContDiff ℝ (n+1) A ∧ HasCompactSupport A ∧
    ∀ φ : Space → ℝ, ContDiff ℝ 2 φ →
      (∫ x in U, ⟪fieldCurl A x,gradient φ x⟫) = work (gradient φ)

theorem CurlDatum.solve (h : CurlDatum n U work) (hn : 1 ≤ n) :
    ∃! v : gradientSpace U, WeakDatum U work v := by
  obtain ⟨A,c,k,e⟩ := h
  have c2 : ContDiff ℝ 2 A := c.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))
  obtain ⟨v,m,_,p,_⟩ := weak_neumann (curl_L2 c2 k U)
  have d : WeakDatum U work ⟨v,m⟩ := fun φ a b => (p φ a b).trans (e φ a)
  exact ⟨_,d,fun _ q => q.unique d⟩

theorem CurlDatum.angular (h : CurlDatum n U work) (mu : MeasurableSet U)
    {v : gradientSpace U} (d : WeakDatum U work v)
    (P : AmbientShift) (inv : ∀ t, P.move t '' U = U) :
    ContDiff ℝ n (fun s => P.pullGradient U s v) := by
  obtain ⟨A,c,k,e⟩ := h
  have dc : ContDiff ℝ n (fieldCurl A) := by
    have eq : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (c.fderiv_right le_rfl)
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  let I : ℝ → ShapeCoefficient := fun _ => BoundedContinuousFunction.const _ (ContinuousLinearMap.id ℝ Space)
  have id : compress U I 0 = ContinuousLinearMap.id ℝ (gradientSpace U) :=
    compress_zero (0 : ℝ →ₗ[ℝ] (Space → Space)) U (fun x => (metric_zero _ x).symm)
  have ia : (compress U I 0).IsInvertible := by
    rw [id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  apply P.orbit_regular mu inv
  apply P.gradient_regular mu inv I 0 contDiff_const isCompact_empty (fun _ _ => rfl) ia dc kc
  intro u
  obtain ⟨a,b⟩ := test_regularity u
  rw [id,ContinuousLinearMap.id_apply,e _ a,← d _ a b]
  change ⟪v.val,(testVector U u).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae U u] with x hx
  rw [hx]

theorem CurlDatum.solenoidal (h : CurlDatum n U work) (hn : 1 ≤ n)
    {v : gradientSpace U} (d : WeakDatum U work v) :
    WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v := by
  obtain ⟨A,c,k,e⟩ := h
  have c2 : ContDiff ℝ 2 A := c.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))
  have dc : ContDiff ℝ n (fieldCurl A) := by
    have eq : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (c.fderiv_right le_rfl)
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  have cf : ContDiff ℝ 1 (fieldCurl A) := dc.of_le (by exact_mod_cast hn)
  intro φ cφ kφ sub
  have eq := interior_test cf kc (U := univ) (subset_univ _) (⟨φ,cφ,kφ⟩ : potentials)
  change (∫ x in univ, ⟪fieldCurl A x,gradient φ x⟫) = -(∫ x, φ x * fieldDiv (fieldCurl A) x) at eq
  simp only [setIntegral_univ,curl_solenoidal c2,mul_zero,integral_zero,neg_zero] at eq
  simp only [ContinuousLinearMap.id_apply,mul_zero,integral_zero,neg_zero]
  have comm (x) : ⟪gradient φ x,v.val x⟫ = ⟪v.val x,gradient φ x⟫ := real_inner_comm _ _
  simp_rw [comm]
  rw [d φ cφ kφ,← e φ cφ,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact eq
  · intro x hx
    have a := notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx)
    simp [_root_.gradient,a.fderiv_eq,Pi.zero_def]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
