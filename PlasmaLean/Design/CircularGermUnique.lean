/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSelection


/-! # Uniqueness on overlapping complex balls with real centers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Set Metric Filter Topology

theorem ball_unique {x y : ℝ × ℝ} {r s : ℝ} {f g : Angular}
    (hf : ∀ z ∈ ball (embedPoint x) r, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ ball (embedPoint y) s, DifferentiableAt ℂ g z)
    (eq : ∀ a : ℝ × ℝ, embedPoint a ∈ ball (embedPoint x) r →
      embedPoint a ∈ ball (embedPoint y) s → f (embedPoint a) = g (embedPoint a))
    {z : Angles} (hx : z ∈ ball (embedPoint x) r) (hy : z ∈ ball (embedPoint y) s) :
    f z = g z := by
  let a := embedPoint (z.1.re,z.2.re)
  let b := embedPoint (z.1.im,z.2.im)
  let L := fun t : ℂ => a + t • b
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have endpt : L Complex.I = z := by
    ext <;> simp [L,a,b,embedPoint,mul_comm Complex.I,Complex.re_add_im]
  have real (t : ℝ) : L t = embedPoint (z.1.re+t*z.1.im,z.2.re+t*z.2.im) := by
    simp [L,a,b,embedPoint]
  let U := L ⁻¹' (ball (embedPoint x) r ∩ ball (embedPoint y) s)
  have op : IsOpen U := (isOpen_ball.inter isOpen_ball).preimage dl.continuous
  have cv : Convex ℝ U := by
    intro p hp q hq c d hc hd cd
    have e : L (c • p + d • q) = c • L p + d • L q := by
      unfold L
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,cd,one_smul,add_smul,
        smul_assoc,smul_assoc]
    exact show L _ ∈ _ from e.symm ▸
      ((convex_ball (embedPoint x) r).inter (convex_ball (embedPoint y) s)) hp hq hc hd cd
  have center (u : ℂ) (v : ℝ) : dist (u.re:ℂ) v ≤ dist u v := by
    simpa [dist_eq_norm,← Complex.ofReal_sub] using Complex.abs_re_le_norm (u-(v:ℂ))
  have start (c : ℝ × ℝ) : dist (L 0) (embedPoint c) ≤ dist z (embedPoint c) := by
    simp only [L,zero_smul,add_zero,Prod.dist_eq]
    exact max_le_max (center _ _) (center _ _)
  have mem : (0:ℂ) ∈ U := ⟨(start x).trans_lt hx,(start y).trans_lt hy⟩
  have fin : Complex.I ∈ U := by simpa [U,endpt] using And.intro hx hy
  have df : DifferentiableOn ℂ (f ∘ L) U :=
    fun w hw => ((hf _ hw.1).comp w (dl w)).differentiableWithinAt
  have dg : DifferentiableOn ℂ (g ∘ L) U :=
    fun w hw => ((hg _ hw.2).comp w (dl w)).differentiableWithinAt
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have agree : ∀ᶠ t : ℝ in 𝓝[≠] 0, f (L t) = g (L t) := by
    filter_upwards [lim (mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem))] with t ht
    change L t ∈ ball (embedPoint x) r ∩ ball (embedPoint y) s at ht
    rw [real] at ht ⊢
    exact eq _ ht.1 ht.2
  have res := (df.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq (dg.analyticOnNhd op)
    cv.isPreconnected mem (lim.frequently agree.frequently) fin
  simpa [endpt] using res

end PlasmaLean.Circular.CoilControl.Newton
