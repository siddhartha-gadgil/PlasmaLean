/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Integrating the phase force over one bounce -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def phaseForce (B : ℝ × ℝ × E → ℝ) (Q : ℝ × ℝ × E → E →L[ℝ] ℝ)
    (p : ℝ × ℝ × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ B p).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp
    (ContinuousLinearMap.inr ℝ ℝ E)) - fderiv ℝ Q p (1,0)

private theorem integral_state_deriv {B : ℝ × ℝ × E → ℝ} {J : ℝ × E → ℝ}
    {a κ : ℝ} {x : E} {U : Set E} (hu : U ∈ 𝓝 x)
    (cb : ∀ y ∈ U, ∀ u ∈ Icc 0 (2*π), ContDiffAt ℝ 1 B (u,a,y))
    (act : ∀ᶠ y in 𝓝 x, (∫ u in 0..2*π, B (u,a,y)) = κ * J (a,y))
    (hk : κ ≠ 0) (v : E) :
    (∫ u in 0..2*π, fderiv ℝ B (u,a,x) (0,0,v)) = κ * fderiv ℝ (fun y => J (a,y)) x v := by
  let F := fun (y : E) (u : ℝ) => B (u,a,y)
  let L := (ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let K := Icc 0 (2*π)
  have d (y : E) (hy : y ∈ U) (u : ℝ) (h : u ∈ K) :
      HasFDerivAt (fun t => F t u) ((fderiv ℝ B (u,a,y)).comp L) y := by
    have dy : HasFDerivAt (fun t : E => (u,a,t)) L y := by
      convert (hasFDerivAt_const (𝕜 := ℝ) u y).prodMk
        ((hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)) using 1
      all_goals rfl
    exact ((cb y hy u h).differentiableAt one_ne_zero).hasFDerivAt.comp y dy
  let p := fun z : E × ℝ => (z.2,a,z.1)
  have cp : Continuous p := by unfold p; fun_prop
  have cf : ContinuousOn F.uncurry (U ×ˢ K) := by
    rintro ⟨y,u⟩ ⟨hy,h⟩
    exact ((cb y hy u h).continuousAt.comp (f := p) cp.continuousAt).continuousWithinAt
  let D := fun z : E × ℝ => fderiv ℝ (fun y => F y z.2) z.1
  have cD : ContinuousOn D (U ×ˢ K) := by
    have c : ContinuousOn (fun z => (fderiv ℝ B (p z)).comp L) (U ×ˢ K) := by
      rintro ⟨y,u⟩ ⟨hy,h⟩
      exact ((((cb y hy u h).continuousAt_fderiv one_ne_zero).comp
        (f := p) cp.continuousAt).clm_comp continuousAt_const).continuousWithinAt
    exact c.congr (fun ⟨y,u⟩ h => (d y h.1 u h.2).fderiv)
  have df : ∀ u ∈ K, DifferentiableOn ℝ (fun y => F y u) U :=
    fun u h y hy => (d y hy u h).differentiableAt.differentiableWithinAt
  have ht : 0 ≤ 2*π := by positivity
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (F := F)
    hu isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self cf df cD
  have ha : HasFDerivAt (fun y => J (a,y))
      (κ⁻¹ • (∫ u in Ioc 0 (2*π), D (x,u))) x := by
    apply (hi.const_mul κ⁻¹).congr_of_eventuallyEq
    filter_upwards [act] with y h
    rw [intervalIntegral.integral_of_le ht] at h
    exact (congrArg (κ⁻¹ * ·) h |>.trans (inv_mul_cancel_left₀ hk _)).symm
  have c : ContinuousOn (fun u => D (x,u)) K :=
    cD.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ h => ⟨mem_of_mem_nhds hu,h⟩)
  have i : Integrable (fun u => D (x,u)) (volume.restrict (Ioc 0 (2*π))) :=
    c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [ha.fderiv,smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ hk,ContinuousLinearMap.integral_apply i]
  rw [← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr
  intro u h
  rw [uIcc_of_le ht] at h
  exact (congrArg (fun f : E →L[ℝ] ℝ => f v) (d x (mem_of_mem_nhds hu) u h).fderiv).symm

variable {B : ℝ × ℝ × E → ℝ} {Q : ℝ × ℝ × E → E →L[ℝ] ℝ}

theorem phaseForce_smooth {p : ℝ × ℝ × E}
    (cb : ∀ n : ℕ, ContDiffAt ℝ n B p) (cq : ∀ n : ℕ, ContDiffAt ℝ n Q p) (n : ℕ) :
    ContDiffAt ℝ n (phaseForce B Q) p := by
  have b : ContDiffAt ℝ n (fderiv ℝ B) p := (cb (n+1)).fderiv_right (by simp)
  have q : ContDiffAt ℝ n (fderiv ℝ Q) p := (cq (n+1)).fderiv_right (by simp)
  exact (b.clm_comp contDiffAt_const).sub (q.clm_apply contDiffAt_const)

theorem phase_force {J : ℝ × E → ℝ} {a κ : ℝ}
    (cb : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n B (u,a,0))
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (act : ∀ᶠ x in 𝓝 (a,(0:E)), (∫ u in 0..2*π, B (u,x)) = κ * J x)
    (per : ∀ᶠ x in 𝓝 (a,(0:E)), Q (0,x) = Q (2*π,x)) (hk : κ ≠ 0) :
    ∀ᶠ x in 𝓝 (a,(0:E)), ∀ v : E, (∫ u in 0..2*π, phaseForce B Q (u,x) v) =
      κ * fderiv ℝ (fun y => J (x.1,y)) x.2 v := by
  let S := {p | ContDiffAt ℝ 1 B p ∧ ContDiffAt ℝ 1 Q p}
  have sub : Icc 0 (2*π) ×ˢ {(a,(0:E))} ⊆ interior S := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    change x = (a,0) at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    have b : ContDiffAt ℝ 1 B (u,a,0) := by simpa using cb u hu 1
    have q : ContDiffAt ℝ 1 Q (u,a,0) := by simpa using cq u hu 1
    exact (b.eventually (by simp)).and (q.eventually (by simp))
  obtain ⟨U,V,_,ho,hU,hV,hS⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  have reg (u) (hu : u ∈ Icc 0 (2*π)) (x) (hx : x ∈ V) : (u,x) ∈ S :=
    interior_subset (hS (show (u,x) ∈ U ×ˢ V from ⟨hU hu,hx⟩))
  filter_upwards [ho.mem_nhds (hV (mem_singleton _)),per,act.eventually_nhds] with x hx hp ha
  intro v
  have t : Tendsto (fun y => (x.1,y)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq := integral_state_deriv (a := x.1) (J := J) (B := B) (x := x.2)
    (t (ho.mem_nhds hx)) (fun _ h u hu => (reg u hu _ h).1) (t.eventually ha) hk v
  have ht : 0 ≤ 2*π := by positivity
  let b := fun u => fderiv ℝ B (u,x) (0,0,v)
  let q := fun u => fderiv ℝ Q (u,x) (1,0) v
  have cp : Continuous (fun u : ℝ => (u,x)) := by fun_prop
  have c : ContinuousOn b (uIcc 0 (2*π)) := by
    rw [uIcc_of_le ht]
    intro u hu
    exact ((((reg u hu x hx).1.continuousAt_fderiv one_ne_zero).comp
      (f := fun u => (u,x)) cp.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have d : ContinuousOn q (uIcc 0 (2*π)) := by
    rw [uIcc_of_le ht]
    intro u hu
    exact (((((reg u hu x hx).2.continuousAt_fderiv one_ne_zero).comp
      (f := fun u => (u,x)) cp.continuousAt).clm_apply continuousAt_const).clm_apply
        continuousAt_const).continuousWithinAt
  have dq (u) (hu : u ∈ uIcc 0 (2*π)) :
      HasDerivAt (fun t => Q (t,x) v) (q u) u := by
    rw [uIcc_of_le ht] at hu
    have du := (hasDerivAt_id' u).prodMk (hasDerivAt_const u x)
    have h := ((reg u hu x hx).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u du
    simpa [q] using h.clm_apply (hasDerivAt_const u v)
  change (∫ u in 0..2*π, b u - q u) = _
  rw [intervalIntegral.integral_sub c.intervalIntegrable d.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt dq d.intervalIntegrable,hp,sub_self,sub_zero]
  exact eq

end PlasmaLean.Circular
