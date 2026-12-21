/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropLaw

/-! # Density of zero-period solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def missing (a γ r : ℝ) (b : ℝ → ℝ → ℝ) :=
  {t | ¬ ∃ x ∈ Icc (a-r) (a+r), x ∈ retained (γ/2) 3 ∧ b x t = 0}

theorem DropLaw.density {a γ : ℝ} {b : ℝ → ℝ → ℝ} (d : DropLaw a b)
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (missing a γ d.r b ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε*h) := by
  obtain ⟨w,ev⟩ := d.roots
  have cp := d.trans
  have lp := d.upper
  have kp := div_pos d.size d.lower
  let R := fun h : ℝ => d.K/d.l*h^(d.k+1)
  have lim : Tendsto R (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ct : Continuous R := by unfold R; fun_prop
      simpa [R] using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with h ph
      exact mul_pos kp (pow_pos (show 0 < h from ph) _)
  refine drop_density (w := w) (D := fun h => d.L/(d.c*h^d.k)) hp hg ha
    (mul_pos (div_pos lp cp) kp) lim ?_
  filter_upwards [drop_band ev,drop_band d.lip,d.der,self_mem_nhdsWithin] with h root lip der ph
  change 0 < h at ph
  have bd (x) (hx : x ∈ Ioc (h/2) h) : |w x-a| ≤ R h :=
    (root x hx).2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((half_pos ph).trans hx.1).le hx.2 _) kp.le)
  refine ⟨by positivity,?_,?_,?_⟩
  · unfold R
    apply le_of_eq
    rw [pow_succ]
    field_simp
  · intro t ht
    refine ⟨bd t ht.2,fun mem => ht.1 ⟨w t,(root t ht.2).1,mem,(root t ht.2).2.1⟩⟩
  · exact drop_slope (mul_pos cp (pow_pos ph _)) (fun t ht => (root t ht).2.1)
      (fun x hx y hy => lip y hy _ (root x hx).1 _ (root y hy).1)
      (fun x hx => der _ (root x hx).1 (bd x hx))

end PlasmaLean.Circular.CoilControl
