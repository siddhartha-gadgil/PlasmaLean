/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.LinearizedFamily

/-! # Smooth dependence on launch data by repeated variational equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Metric
open scoped Topology

/-- Induction at the zero trajectory. A small initial operator B in the
lifted equation has solution J(t) ∘ B. Restricting to B = ε Id recovers
the derivative on a neighbourhood, without differentiating a limit. -/
theorem smooth_endpoint (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {T : ℝ} {F : ℝ → E → E} {X : E → ℝ → E},
    0 ≤ T →
    (∀ t ∈ Icc (-T) T, ∀ m : ℕ, ContDiffAt ℝ m (Function.uncurry F) (t,0)) →
    (∀ᶠ y in 𝓝 (0:E), X y 0 = y ∧ ∀ t ∈ Icc (-T) T, HasDerivAt (X y) (F t (X y t)) t) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0:E), ∀ t ∈ Icc (-T) T, ‖X y t‖ < δ) →
    ContDiffAt ℝ n (fun y => X y T) 0 := by
  induction n with
  | zero =>
    intro E _ _ _ T F X ht sm hs small
    obtain ⟨J,_,_,hj⟩ := family (F := F) (X := X) ht (fun t h => sm t h 1) hs small
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,hj,fun y hy => hy.2.1.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro E _ _ _ T F X ht sm hs small
    obtain ⟨J,M,hm,hj⟩ := family (F := F) (X := X) ht (fun t h => sm t h 1) hs small
    let P := E × (E →L[ℝ] E)
    let G : ℝ → P → P := fun t y => (F t y.1,(spatial F t y.1).comp y.2)
    let Y : P → ℝ → P := fun y t => (X y.1 t,(J y.1 t).comp y.2)
    have sg : ∀ t ∈ Icc (-T) T, ∀ m : ℕ,
        ContDiffAt ℝ m (Function.uncurry G) (t,0) := by
      intro t h m
      let f := fun y : ℝ × (E × (E →L[ℝ] E)) => (y.1,y.2.1)
      have cf : ContDiffAt ℝ m f (t,0) := by unfold f; fun_prop
      have d : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry F)) (f (t,0)) :=
        (sm t h (m+1)).fderiv_right (by simp)
      have a := (d.comp (t,0) cf).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℝ E))
      have b : ContDiffAt ℝ m (fun y : ℝ × (E × (E →L[ℝ] E)) => y.2.2) (t,0) := by fun_prop
      exact ((sm t h m).comp (t,0) cf).prodMk (a.clm_comp b)
    have fst : Tendsto (fun y : P => y.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    have sy : ∀ᶠ y in 𝓝 (0:P), Y y 0 = y ∧ ∀ t ∈ Icc (-T) T,
        HasDerivAt (Y y) (G t (Y y t)) t := by
      filter_upwards [fst.eventually (hs.and hj)] with y h
      refine ⟨by simp [Y,h.1.1,h.2.1],fun t h' => ?_⟩
      have d := ((h.2.2.2 t h').1).clm_comp (hasDerivAt_const t y.2)
      simp only [ContinuousLinearMap.comp_zero,add_zero] at d
      exact (h.1.2 t h').prodMk d
    have smallY : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0:P), ∀ t ∈ Icc (-T) T, ‖Y y t‖ < δ := by
      intro δ hd
      have sb : ∀ᶠ y in 𝓝 (0:P), M * ‖y.2‖ < δ :=
        (continuous_const.mul continuous_snd.norm).continuousAt.eventually
          (gt_mem_nhds (by simpa using hd))
      filter_upwards [fst.eventually ((small δ hd).and hj),sb] with y h b t h'
      rw [Prod.norm_def]
      exact max_lt (h.1 t h') (((J y.1 t).opNorm_comp_le y.2).trans_lt
        ((mul_le_mul_of_nonneg_right (h.2.2.2 t h').2 (norm_nonneg _)).trans_lt b))
    have cy := ih ht sg sy smallY
    let L := fun e : ℝ => ((0:E),e • ContinuousLinearMap.id ℝ E)
    have cl : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have h : Continuous L := by unfold L; fun_prop
      simpa [L,Prod.mk_zero_zero] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    obtain ⟨e,he,ce⟩ := (eventually_mem_nhdsWithin.and
      (cl.eventually (cy.eventually (by simp)))).exists
    have hn : e ≠ 0 := he
    have q : ContDiffAt ℝ n (fun z : E => (z,e • ContinuousLinearMap.id ℝ E)) 0 := by fun_prop
    have cj := (ce.comp 0 q).snd.const_smul e⁻¹
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => J z T,⟨_,hj,fun z hz => hz.2.1⟩,?_⟩
    simpa [Y,Function.comp_def,ContinuousLinearMap.comp_smul,inv_smul_smul₀ hn] using cj

end PlasmaLean.Circular.FlowVariation
