/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDirection

/-! # Traces of vacuum equations for a twice differentiable extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Filter Topology Fields Vacuum

variable {Ω U : Set Space} {B : Space → Space}

private theorem extend_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Space} (hx : x ∈ closure Ω) (sm : ContDiffAt ℝ 1 B x)
    (L : (Space →L[ℝ] Space) →L[ℝ] E) (eq : ∀ y ∈ Ω, L (fderiv ℝ B y) = 0) :
    L (fderiv ℝ B x) = 0 := by
  have c : ContinuousAt (L ∘ fderiv ℝ B) x :=
    L.continuous.continuousAt.comp (sm.fderiv_right (m := 0) (by simp)).continuousAt
  have sub : (L ∘ fderiv ℝ B) '' Ω ⊆ {(0 : E)} := by
    rintro _ ⟨y,hy,rfl⟩
    exact eq y hy
  exact closure_minimal sub isClosed_singleton (c.continuousWithinAt.mem_closure_image hx)

private theorem extend_direction_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sub : Ω ⊆ U) (op : IsOpen U) (sm : ContDiffOn ℝ 2 B U) (o : IsOpen Ω)
    (L : (Space →L[ℝ] Space) →L[ℝ] E) (eq : ∀ x ∈ Ω, L (fderiv ℝ B x) = 0)
    (v x : Space) (hx : x ∈ U ∩ closure Ω) : L (fderiv ℝ (directional B v) x) = 0 := by
  have c (y) (hy : y ∈ U) := (sm.contDiffAt (op.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)
  apply extend_zero hx.2 ((c x hx.1).clm_apply (contDiffAt_const (c := v))) L
  intro y hy
  have d := ((c y (sub hy)).differentiableAt one_ne_zero).hasFDerivAt
  have sym := (sm.contDiffAt (op.mem_nhds (sub hy))).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  have e : fderiv ℝ (directional B v) y = fderiv ℝ (fderiv ℝ B) y v := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ Space v) ∘ fderiv ℝ B) y = _
    rw [(((ContinuousLinearMap.apply ℝ Space v).hasFDerivAt).comp y d).fderiv]
    exact ContinuousLinearMap.ext fun u => sym.eq u v
  have z : L ∘ fderiv ℝ B =ᶠ[𝓝 y] fun _ => 0 :=
    (o.eventually_mem hy).mono fun t ht => eq t ht
  have h := (L.hasFDerivAt.comp y d).unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq z)
  change L (fderiv ℝ (directional B v) y) = 0
  rw [e]
  exact DFunLike.congr_fun h v

theorem boundary_equations (_sub : Ω ⊆ U) (op : IsOpen U) (sm : ContDiffOn ℝ 2 B U)
    (vac : VacuumField Ω B) (x : Space) (hx : x ∈ U ∩ closure Ω) :
    divOp (fderiv ℝ B x) = 0 ∧ curlOp (fderiv ℝ B x) = 0 := by
  have c : ContDiffAt ℝ 1 B x := (sm.contDiffAt (op.mem_nhds hx.1)).of_le (by norm_num)
  rw [Sanity.divOp_eq_divergence,Sanity.curlOp_eq_curl]
  constructor
  · apply extend_zero hx.2 c divergenceCLM
    intro y hy
    simpa only [fieldDiv,Sanity.divOp_eq_divergence,divergence] using vac.div_eq_zero y hy
  · apply extend_zero hx.2 c curlCLM
    intro y hy
    simpa only [fieldCurl,Sanity.curlOp_eq_curl,curl] using vac.curl_eq_zero y hy

theorem boundary_direction (sub : Ω ⊆ U) (op : IsOpen U) (sm : ContDiffOn ℝ 2 B U)
    (vac : VacuumField Ω B) (v x : Space) (hx : x ∈ U ∩ closure Ω) :
    divOp (fderiv ℝ (directional B v) x) = 0 ∧ curlOp (fderiv ℝ (directional B v) x) = 0 := by
  rw [Sanity.divOp_eq_divergence,Sanity.curlOp_eq_curl]
  constructor
  · apply extend_direction_zero sub op sm vac.isOpen divergenceCLM _ v x hx
    intro y hy
    simpa only [fieldDiv,Sanity.divOp_eq_divergence,divergence] using vac.div_eq_zero y hy
  · apply extend_direction_zero sub op sm vac.isOpen curlCLM _ v x hx
    intro y hy
    simpa only [fieldCurl,Sanity.curlOp_eq_curl,curl] using vac.curl_eq_zero y hy

end PlasmaLean.Circular.CoilControl
