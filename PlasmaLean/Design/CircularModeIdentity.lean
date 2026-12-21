/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDefs

/-! # Uniqueness of continuation from the real angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology

private theorem line_identity {f g : ℂ → ℂ} {s : ℝ}
    (hf : ∀ z : ℂ, |z.im| < s → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, |z.im| < s → DifferentiableAt ℂ g z)
    (real : ∀ x : ℝ, f x = g x) {z : ℂ} (hz : |z.im| < s) : f z = g z := by
  let U := {w : ℂ | |w.im| < s}
  have op : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have cv : Convex ℝ U := by
    have eq : U = Complex.imCLM.toLinearMap ⁻¹' Ioo (-s) s := by
      ext w
      change |w.im| < s ↔ -s < w.im ∧ w.im < s
      exact abs_lt
    rw [eq]
    exact (convex_Ioo _ _).linear_preimage _
  have df : DifferentiableOn ℂ f U := fun w hw => (hf w hw).differentiableWithinAt
  have dg : DifferentiableOn ℂ g U := fun w hw => (hg w hw).differentiableWithinAt
  have mem : (0 : ℂ) ∈ U := by simpa [U] using (abs_nonneg _).trans_lt hz
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact (df.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq (dg.analyticOnNhd op)
    cv.isPreconnected mem (lim.frequently (Eventually.of_forall real).frequently) hz

/-- Continue in the first angle with the second real, then in the second
with the first angle fixed anywhere in the strip. -/
theorem strip_identity {f g : Angles → ℂ} {s : ℝ}
    (hf : ∀ z ∈ strip s, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ strip s, DifferentiableAt ℂ g z)
    (real : ∀ x y : ℝ, f (x,y) = g (x,y)) : ∀ z ∈ strip s, f z = g z := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine line_identity (f := fun w => f (x,w)) (g := fun w => g (x,w))
    (fun w hw => (hf (x,w) ⟨hx,hw⟩).comp w (by fun_prop))
    (fun w hw => (hg (x,w) ⟨hx,hw⟩).comp w (by fun_prop)) ?_ hy
  intro t
  have ht : |(t : ℂ).im| < s := by simpa using (abs_nonneg _).trans_lt hx
  exact line_identity (f := fun w => f (w,t)) (g := fun w => g (w,t))
    (fun w hw => (hf (w,t) ⟨hw,ht⟩).comp w (by fun_prop))
    (fun w hw => (hg (w,t) ⟨hw,ht⟩).comp w (by fun_prop)) (fun u => real u t) hx

end PlasmaLean.Circular.CoilControl.Newton
