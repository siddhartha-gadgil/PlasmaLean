/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropLaw
public import PlasmaLean.Design.CircularDropTiny

/-! # From pressure derivatives at the seed to the full band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- The derivative lower bound is needed only at the original winding.
Higher derivatives have a common bound, with no frequency derivatives. -/
structure DropJet (a : ℝ) (b : ℝ → ℝ → ℝ) extends DropBounds a b where
  J : ℕ → ℝ → ℝ → ℝ
  init : J 0 = b
  ρ : ℝ
  pos : 0 < ρ
  M : ℝ
  diff : ∀ x ∈ Icc (a-r) (a+r), ∀ j ≤ k+1, ∀ t ∈ Ioc 0 ρ,
    HasDerivAt (J j x) (J (j+1) x t) t
  top : ∀ x ∈ Icc (a-r) (a+r), ∀ t ∈ Ioc 0 ρ, |J (k+1+1) x t| ≤ M
  seed : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (h/2) h, 2*c*h^k ≤ |J 1 a t|

def DropJet.law {a : ℝ} {b : ℝ → ℝ → ℝ} (d : DropJet a b) : DropLaw a b where
  toDropBounds := d.toDropBounds
  der := by
    obtain ⟨r,pr,lip⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp d.lip
    let R := min d.ρ (r/2)
    have pos : 0 < R := lt_min d.pos (half_pos pr)
    have sub : Ioc 0 R ⊆ Ioc 0 d.ρ := Ioc_subset_Ioc le_rfl (min_le_left _ _)
    have base : a ∈ Icc (a-d.r) (a+d.r) := by simp [d.radius.le]
    have ev := tiny_first d.k (M := d.M+d.M)
      (mul_pos d.upper (div_pos d.size d.lower)) d.trans pos
    filter_upwards [ev,d.seed,(eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h est seed small ph
    intro x hx near t ht
    let f := fun j s => d.J j x s - d.J j a s
    have low (s) (hs : s ∈ Ioc 0 R) : |f 0 s| ≤ d.L*(d.K/d.l)*h^(d.k+1) := by
      have sr : s ∈ Ioo 0 r := ⟨hs.1,(hs.2.trans (min_le_right _ _)).trans_lt
        (half_lt_self pr)⟩
      have le : |b x s - b a s| ≤ d.L*dist x a := lip sr x hx a base
      unfold f
      rw [d.init,mul_assoc]
      rw [Real.dist_eq] at le
      exact le.trans (mul_le_mul_of_nonneg_left near d.upper.le)
    have diff (j) (hj : j ≤ d.k+1) (s) (hs : s ∈ Ioc 0 R) :
        HasDerivAt (f j) (f (j+1) s) s := by
      simpa [f,Pi.sub_def] using! (d.diff x hx j hj s (sub hs)).sub
        (d.diff a base j hj s (sub hs))
    have e := est t ht f diff low (fun s hs => (abs_sub _ _).trans
      (add_le_add (d.top _ hx s (sub hs)) (d.top _ base s (sub hs))))
    have st : t ∈ Ioc 0 d.ρ := sub ⟨(half_pos (show 0 < h from ph)).trans ht.1,
      ht.2.trans small.le⟩
    refine ⟨d.J 1 x t,by simpa [d.init] using d.diff x hx 0 (by omega) t st,?_⟩
    unfold f at e
    linarith [seed t ht,abs_sub_abs_le_abs_sub (d.J 1 a t) (d.J 1 x t),
      abs_sub_comm (d.J 1 x t) (d.J 1 a t)]

end PlasmaLean.Circular.CoilControl
