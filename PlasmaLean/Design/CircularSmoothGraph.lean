/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothFit


/-! # Approximation of a lifted invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

open Filter Topology

theorem graph_fit
    (scalar : ∀ (f : ℝ → ℝ), ContDiff ℝ 17 f → Function.Periodic f (2*π) →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ X, ScalarFit f C δ n X)
    {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E) (δ : ℝ) (pd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ X, GraphFit g C δ n X := by
  let f := fun t => g.H t - t
  let i := fun t => r + g.V t
  have cf : ContDiff ℝ 17 f := g.bounds.1.1.sub contDiff_id
  have pf : Function.Periodic f (2*π) := by intro t; simp [f,g.degree]
  have ci : ContDiff ℝ 17 i := contDiff_const.add g.bounds.1.2
  have pi : Function.Periodic i (2*π) := fun t => congrArg (r + ·) (g.periodic t)
  obtain ⟨A,pa,fa⟩ := scalar f cf pf (δ/2) (half_pos pd)
  obtain ⟨B,pb,fb⟩ := scalar i ci pi δ pd
  refine ⟨max A B,pa.trans_le (le_max_left _ _),?_⟩
  have small := (mesh_zero.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith : (0:ℝ) < δ/64))
  filter_upwards [fa,fb,small] with n ha hb hn
  obtain ⟨U,u⟩ := ha
  obtain ⟨V,v⟩ := hb
  refine ⟨fun z => (U z + z,V z),(u.hol.add differentiable_id).prodMk v.hol,?_,?_,?_,?_,?_⟩
  · intro t
    exact ⟨by simp [u.real],v.real t⟩
  · intro z
    simp only [u.per z,v.per z,Prod.ext_iff,Prod.fst_add,Prod.snd_add,add_zero,add_assoc]
    trivial
  · intro z hz
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,embedPoint,InvariantGraph.X]
    refine max_le ?_ (v.close z hz)
    have im : ‖z-(z.re:ℂ)‖ = |z.im| := by
      rw [show z-(z.re:ℂ) = z.im*Complex.I by apply Complex.ext <;> simp]
      simp
    rw [show U z + z - (g.H z.re:ℂ) = (U z - (f z.re:ℂ)) + (z-(z.re:ℂ)) by
      simp only [f,Complex.ofReal_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    change mesh n < δ/64 at hn
    linarith [u.close z hz]
  · intro z hz
    have dx := (((u.hol z).hasDerivAt.add (hasDerivAt_id' z)).prodMk (v.hol z).hasDerivAt).deriv
    have df : deriv f z.re = deriv g.H z.re - 1 :=
      (((g.bounds.1.1.differentiable (by norm_num) z.re).hasDerivAt).sub
        (hasDerivAt_id' z.re)).deriv
    simp only [Pi.add_apply] at dx
    rw [dx]
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,embedPoint]
    refine max_le ?_ (v.slope z hz)
    have hu := u.slope z hz
    rw [df,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_eq_add_sub] at hu
    exact hu.trans (half_le_self pd.le)
  · intro t
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,embedPoint,InvariantGraph.X]
    have hu := u.error t
    rw [show (f t:ℂ) = (g.H t:ℂ) - t by simp [f],sub_sub_eq_add_sub] at hu
    have p := pow_nonneg (mesh_pos n).le 12
    exact max_le (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p))
      ((v.error t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
