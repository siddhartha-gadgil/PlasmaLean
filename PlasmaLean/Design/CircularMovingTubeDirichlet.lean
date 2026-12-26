/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBandBulk

/-! # Uniform extension of test functions from a two-sided tube -/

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

open CurvedFace

open CoilControl.SmoothBoundary

def angularDensity (u : BoxPoint → ℝ) (p : BoxPoint) :=
  (fderiv ℝ u p (1,0))^2 + (fderiv ℝ u p (0,(1,0)))^2 + (fderiv ℝ u p (0,(0,1)))^2

theorem angularDensity_cont {u : BoxPoint → ℝ} (cu : ContDiff ℝ 2 u) :
    Continuous (angularDensity u) := by
  have c := cu.continuous_fderiv (by norm_num)
  unfold angularDensity
  fun_prop

theorem CurvedFace.tube_dirichlet (i : CurvedFace) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ u : BoxPoint → ℝ, ContDiff ℝ 2 u →
      (∀ r, Periodic (fun q => u (r,q))) →
      (∀ r : ℝ, ρ ≤ |r| → ∀ q, u (r,q) = 0) →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∀ x ∈ K, f x = 0) ∧ (∀ q, f (i.toTestFace.map q) = u (0,q)) ∧
        dirichlet f ≤ C * ∫ p in cellBand ρ, angularDensity u p := by
  obtain ⟨δ,A,pδ,pA,bulk⟩ := i.band_bulk
  obtain ⟨ε,B,pε,pB,grad⟩ := i.tube_gradient
  obtain ⟨d,pd,hd,ext⟩ := i.compact_tube ck off (lt_min pδ pε)
  refine ⟨d/2,A*B,half_pos pd,mul_pos pA pB,?_⟩
  intro u cu per vanish
  obtain ⟨f,cf,kf,zf,eq,supp⟩ := ext u cu per vanish
  refine ⟨f,cf,kf,zf,fun q => ?_,?_⟩
  · simpa [tube,ray] using eq 0 (by simpa using pd) q
  let D := i.tube '' cellBand (d/2)
  let P := fun x => ‖_root_.gradient f x‖^2
  have c₁ : ContDiff ℝ 1 f := cf.of_le (by norm_num)
  have cg : Continuous (_root_.gradient f) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c₁.continuous_fderiv one_ne_zero)
  have cp : Continuous P := cg.norm.pow 2
  have outside (x) (hx : x ∉ D) : P x = 0 := by
    have h : x ∉ tsupport f := fun m => hx (supp m)
    have e : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
    simp [P,_root_.gradient,e.fderiv_eq]
  have vd := half_lt_self pd
  have j := bulk _ (half_pos pd) (vd.trans (lt_min_iff.mp hd).1) D (Subset.refl _) P cp
    (fun x => sq_nonneg _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside] at j
  apply j.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pA.le
  rw [← integral_const_mul]
  have compact := compact_cellBand (d/2)
  apply setIntegral_mono_on ((cp.comp (i.tube_analytic i.normal_analytic).continuous).continuousOn.integrableOn_compact compact)
    ((continuous_const.mul (angularDensity_cont cu)).continuousOn.integrableOn_compact compact)
    compact.measurableSet
  rintro ⟨r,q⟩ h
  have hr : |r| < d := (abs_le.mpr h.1).trans_lt vd
  have e : f ∘ i.tube =ᶠ[𝓝 (r,q)] u := by
    filter_upwards [(continuous_fst.abs.continuousAt (x := (r,q))).eventually (gt_mem_nhds hr)]
      with p hp
    exact eq p.1 hp p.2
  simp only [Pi.mul_apply,angularDensity]
  rw [← e.fderiv_eq]
  exact grad r (hr.trans (lt_min_iff.mp hd).2) q h.2 f c₁

end Persist
end PlasmaLean.Circular.Construction.Flow
