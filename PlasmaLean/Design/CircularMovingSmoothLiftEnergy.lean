/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLift
public import PlasmaLean.Design.CircularMovingSynthesisJoint

/-! # Physical energy of a shifted collar field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff


open Frequency CurvedFace

/-- Energy controlling both a displacement and its linearized metric. -/
def motionEnergy (U : Space → Space) :=
  ∫ x, ‖fderiv ℝ U x‖^2 + ‖U x‖^2

private theorem vector_pull {P : BoxPoint → Space} {f : Space → Space} {p : BoxPoint} {C : ℝ}
    (dp : DifferentiableAt ℝ P p) (df : DifferentiableAt ℝ f (P p))
    (co : ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ P p v‖) (pc : 0 ≤ C) :
    ‖fderiv ℝ f (P p)‖ ≤ C * ‖fderiv ℝ (f ∘ P) p‖ := by
  let A := fderiv ℝ P p
  have inj : Function.Injective A.toLinearMap := by
    intro x y e
    have h := co (x-y)
    change A x = A y at e
    change ‖x-y‖ ≤ C * ‖A (x-y)‖ at h
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have sur : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨w,hw⟩ := sur v
  change fderiv ℝ P p w = v at hw
  have bd := ((fderiv ℝ (f ∘ P) p).le_opNorm w).trans
    (mul_le_mul_of_nonneg_left (co w) (norm_nonneg _))
  rw [fderiv_comp p df dp,ContinuousLinearMap.comp_apply,hw,← mul_assoc,mul_comm _ C] at bd
  rwa [fderiv_comp p df dp]

/-- Transfer any vector displacement supported on the inner half of a small
strip by controlling its pullback in the three flat variables. -/
theorem CurvedFace.motion_transfer (i : CurvedFace) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < δ →
    ∀ U : Space → Space, ContDiff ℝ 1 U →
    (∀ y, y ∉ i.tube '' cellBand (d/2) → U y = 0) →
    ∀ F : BoxPoint → Space, ContDiff ℝ 1 F →
    (∀ r, |r| ≤ d → ∀ q, U (i.tube (r,q)) = F (r,q)) →
    motionEnergy U ≤ C * ∫ p in cellBand (d/2), ‖fderiv ℝ F p‖^2 + ‖F p‖^2 := by
  obtain ⟨δ,A,pδ,pA,bulk⟩ := i.band_bulk
  obtain ⟨ε,B,pε,pB,co⟩ := i.tube_coercive
  refine ⟨min δ ε,A*(B^2+1),lt_min pδ pε,by positivity,?_⟩
  intro d pd hd U cu zero F cf eq
  let D := i.tube '' cellBand (d/2)
  let H := fun y => ‖fderiv ℝ U y‖^2 + ‖U y‖^2
  have ch : Continuous H :=
    ((cu.continuous_fderiv one_ne_zero).norm.pow 2).add (cu.continuous.norm.pow 2)
  have cp := compact_cellBand (d/2)
  have ct := (i.tube_analytic i.normal_analytic).continuous
  have outside (x) (hx : x ∉ D) : H x = 0 := by
    have e : U =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(cp.image ct).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact zero y hy
    simp [H,e.self_of_nhds,e.fderiv_eq]
  have j := bulk _ (half_pos pd) ((half_lt_self pd).trans (lt_min_iff.mp hd).1) D
    (Subset.refl _) H ch (fun _ => by unfold H; positivity)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside] at j
  refine j.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pA.le
  rw [← integral_const_mul]
  have cg := ((cf.continuous_fderiv one_ne_zero).norm.pow 2).add (cf.continuous.norm.pow 2)
  apply setIntegral_mono_on ((ch.comp ct).continuousOn.integrableOn_compact cp)
    ((continuous_const.mul cg).continuousOn.integrableOn_compact cp) cp.measurableSet
  rintro ⟨r,q⟩ h
  have hr : |r| < d := (abs_le.mpr h.1).trans_lt (half_lt_self pd)
  have e : U ∘ i.tube =ᶠ[𝓝 (r,q)] F := by
    filter_upwards [(continuous_fst.abs.continuousAt (x := (r,q))).eventually (gt_mem_nhds hr)]
      with p hp
    exact eq p.1 hp.le p.2
  have l := vector_pull (i.tube_analytic i.normal_analytic (r,q) trivial).differentiableAt
    (cu.differentiable one_ne_zero _) (co r (hr.trans (lt_min_iff.mp hd).2) q h.2) pB.le
  rw [e.fderiv_eq] at l
  simp only [H,Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply]
  rw [eq r hr.le]
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) l 2) le_rfl).trans
  rw [mul_pow]
  nlinarith only [sq_nonneg ‖fderiv ℝ F (r,q)‖,sq_nonneg (B*‖F (r,q)‖)]

end PlasmaLean.Circular.Construction.Flow.Persist
