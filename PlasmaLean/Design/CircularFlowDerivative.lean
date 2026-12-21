/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.LinearizedFamily

/-! # The derivative of an autonomous flow along any trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {φ : ℝ → E → E}

/-- Recenter the variational family along the given orbit. Joint continuity
on a compact time interval makes the recentered trajectories uniformly small. -/
theorem autonomous (hf : ContDiff ℝ 1 f)
    (joint : Continuous (fun p : ℝ × E => φ p.1 p.2)) (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t)
    (x : E) {T : ℝ} (ht : 0 ≤ T) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      HasFDerivAt (φ T) (J T) x ∧ ∀ t ∈ Icc (-T) T,
        HasDerivAt J ((fderiv ℝ f (φ t x)).comp (J t)) t := by
  let X (y : E) (t : ℝ) := φ t (x+y) - φ t x
  let F (t : ℝ) (y : E) := f (φ t x + y) - f (φ t x)
  have orbit : ContDiff ℝ 1 (fun t => φ t x) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (ode x t).differentiableAt, ?_⟩
    rw [show _root_.deriv (fun t => φ t x) = fun t => f (φ t x) from funext fun t => (ode x t).deriv]
    exact hf.continuous.comp (continuous_iff_continuousAt.mpr fun t => (ode x t).continuousAt)
  have sm : ContDiff ℝ 1 (Function.uncurry F) :=
    (hf.comp ((orbit.comp contDiff_fst).add contDiff_snd)).sub (hf.comp (orbit.comp contDiff_fst))
  have solve (y : E) : X y 0 = y ∧ ∀ t ∈ Icc (-T) T, HasDerivAt (X y) (F t (X y t)) t := by
    refine ⟨by simp [X,start], fun t _ => ?_⟩
    simpa [X,F,Pi.sub_def] using (ode (x+y) t).sub (ode x t)
  have small (δ : ℝ) (pd : 0 < δ) :
      ∀ᶠ y in 𝓝 (0:E), ∀ t ∈ Icc (-T) T, ‖X y t‖ < δ := by
    have c : Continuous (fun p : ℝ × E => X p.2 p.1) :=
      (joint.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
        (orbit.continuous.comp continuous_fst)
    have incl : Icc (-T) T ×ˢ {(0:E)} ⊆ {p : ℝ × E | ‖X p.2 p.1‖ < δ} := by
      rintro ⟨t,y⟩ ⟨_,hy⟩
      change y = 0 at hy
      simp [hy,X,pd]
    obtain ⟨u,v,_,ov,su,sv,sub⟩ := generalized_tube_lemma isCompact_Icc
      isCompact_singleton (isOpen_lt c.norm continuous_const) incl
    filter_upwards [ov.mem_nhds (sv (mem_singleton _))] with y hy
    exact fun t h => sub (show (t,y) ∈ u ×ˢ v from ⟨su h,hy⟩)
  obtain ⟨J,_,_,h⟩ := family (X := X) (F := F) ht
    (fun _ _ => sm.contDiffAt) (Eventually.of_forall solve) small
  obtain ⟨j0,jx,jt⟩ := h.self_of_nhds
  refine ⟨J 0,j0,?_,?_⟩
  · have d := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
    have a := (show HasFDerivAt (fun z => X z T) (J 0 T) (x-x) by simpa using jx).comp (f := fun y => y-x) x d
    simpa [X, Function.comp_def, id] using a.add_const (φ T x)
  intro t h
  have e : spatial F t 0 = fderiv ℝ f (φ t x) := by
    have d := ((sm.differentiable one_ne_zero) (t,0)).hasFDerivAt.comp (0:E)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0:E))
    have b := (hasFDerivAt_id (𝕜 := ℝ) (0:E)).const_add (φ t x)
    have df := (hf.differentiable one_ne_zero (φ t x + id (0:E))).hasFDerivAt.comp (0:E) b
    apply d.unique
    simpa [Function.comp_def, Function.uncurry, F, id] using df.sub_const (f (φ t x))
  have zz : X 0 t = 0 := by simp [X]
  simpa only [zz,e] using (jt t h).1

end PlasmaLean.Circular.FlowVariation
