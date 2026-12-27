/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothAway

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Vacuum Stress PhaseData Forms CoilControl

theorem magnetic_gradient (φ ψ : ScalarTest) (x b : Space) :
    inner ℂ (gradients φ ψ x) (magnetic b) = conj (fderiv ℝ (⇑ψ) x b) := by
  have e : b = b 0 • coord 0 + b 1 • coord 1 + b 2 • coord 2 := by
    ext i
    fin_cases i <;> simp [coord]
  nth_rw 2 [e]
  simp only [map_add,map_smul,gradients,add_apply,part_apply,
    DifferentiableAt.lineDeriv_eq_fderiv (ψ.differentiable x)]
  simp [magnetic,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply,Complex.real_smul]
  ring

theorem magnetic_divergence {F : Space → Space} (w : WeakSolenoidal univ F)
    {u : State} (e : ∀ᵐ x, u x = magnetic (F x))
    (φ ψ : ScalarTest) (h : HasCompactSupport (⇑ψ)) :
    divergence u φ ψ = 0 := by
  have b (L : ℂ →L[ℝ] ℝ) : ∫ x, L (fderiv ℝ (⇑ψ) x (F x)) = 0 := by
    have y := w (L ∘ ⇑ψ) (L.contDiff.comp (ψ.smooth 1)) (h.comp_left (map_zero L))
      (subset_univ _)
    simpa only [fderiv_comp _ L.differentiableAt (ψ.differentiable _),L.fderiv,
      ContinuousLinearMap.comp_apply] using y.2
  let v := (gradients φ ψ).toLp 2 volume
  have a : (fun x => inner ℂ (v x) (u x)) =ᵐ[volume]
      (fun x => conj (fderiv ℝ (⇑ψ) x (F x))) := by
    filter_upwards [e,(gradients φ ψ).coeFn_toLp (p:=2) (by norm_num)] with x m n
    exact (congrArg₂ (inner ℂ) n m).trans (magnetic_gradient φ ψ x _)
  rw [divergence,L2.inner_def,integral_congr_ae a,neg_eq_zero]
  have z := (L2.integrable_inner (𝕜:=ℂ) v u).congr a
  apply Complex.ext
  · rw [← RCLike.re_to_complex,← integral_re z]
    simpa [RCLike.re_to_complex] using b Complex.reCLM
  rw [← RCLike.im_to_complex,← integral_im z]
  simp [RCLike.im_to_complex,integral_neg,show (∫ x, (fderiv ℝ (⇑ψ) x (F x)).im) = 0 from b Complex.imCLM]

theorem coil_initial {l : ℝ} {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B D E : AnglePoint → Space} (v : TraceVacuum l j A B D E)
    {H : Space → Space} {W : Set Space}
    (vac : VacuumField W H) (sub : K ⊆ W) (ej : j = jet K n H)
    (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (Ψ : Space ≃ₜ Space)
    (face : ∀ r, Ψ (i.toTestFace.map r) = torusMap v.R v.z r)
    (dom : Ψ '' core i.R i.z = core v.R v.z) :
    WeakSolenoidal univ (v.field H-H) ∧
    ∃ u : State, RealState u ∧ (∀ᵐ x, u x = magnetic ((v.field H-H) x)) ∧
      (∀ (a : Space) (R : ℝ), Metric.closedBall a R ⊆ away v → WaveZone.Stationary u a R) ∧
      ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence u φ ψ = 0 := by
  have s : range (torusMap v.R v.z) ⊆ W := by
    rintro _ ⟨r,rfl⟩
    apply sub
    apply interior_subset
    apply v.inside
    apply subset_closure
    apply v.nested
    rw [← dom,← Ψ.image_closure,i.closure_core_eq oi]
    exact ⟨_,Or.inr (mem_range_self r),face r⟩
  have z := weak_step v vac sub ej s
  obtain ⟨u,h,b,d⟩ := stepped_initial v vac sub
  exact ⟨z,u,h,b,d,magnetic_divergence z b⟩

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
