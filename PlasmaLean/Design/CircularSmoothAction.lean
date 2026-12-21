/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMirrors
public import PlasmaLean.Theory.Circular.WellSmooth

/-! # Smoothness of the physical one-pass action at the circular axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


variable {p : Poly} {θ : ℝ} (g : Flow p π)

theorem labelAction_smooth (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (n : ℕ) : ContDiffAt ℝ n (g.labelAction θ) 0 := by
  obtain ⟨l,r,el,er,cl,cr,h⟩ := g.moving_mirrors hh hp ht
  let w := fun x : ℝ × Plane => g.length x.2.1 x.2.2 1 x.1
  have roots : ∀ᶠ z in 𝓝 (0:Plane),
      g.well θ (l z,z) = 0 ∧ g.well θ (r z,z) = 0 ∧ l z < r z := by
    filter_upwards [h] with z hz
    obtain ⟨_,hl,hr,_,a,b,_⟩ := hz.1
    exact ⟨sub_eq_zero.mpr a.symm,sub_eq_zero.mpr b.symm,hl.trans hr⟩
  have inside {t : ℝ} (hm : t ∈ Icc (l 0) (r 0)) : t ∈ Ioo (-π) π :=
    ⟨by linarith [ht.2,hm.1],by linarith [ht.2,hm.2]⟩
  have cf := fun t h => g.well_smooth hh hp θ (inside (t := t) h)
  have cw (t : ℝ) (hm : t ∈ Icc (l 0) (r 0)) (j : ℕ) : ContDiffAt ℝ j w (t,0) :=
    g.length_smooth hh hp (inside hm) j
  have pos (t : ℝ) (hm : t ∈ Ioo (l 0) (r 0)) : 0 < g.well θ (t,0) :=
    sub_pos.mpr ((h.self_of_nhds.1.2.2.2.2.2.2.2.2.1 t
      (Ioo_subset_Icc_self (inside (Ioo_subset_Icc_self hm)))).mpr hm)
  have d (t : ℝ) (hm : t ∈ Ioo (-π) π) :
      deriv (fun x => g.well θ (x,0)) t = -sin t := by
    have a := ((g.well_smooth hh hp θ hm 1).differentiableAt (by simp)).hasFDerivAt
    exact (a.comp_hasDerivAt (f := fun x : ℝ => (x,(0:Plane))) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:Plane)))).deriv.trans
        (g.well_derivative hh hp θ hm)
  have b := roots.self_of_nhds.2.2.le
  have sn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  apply (well_integral_smooth cl cr roots cf cw pos ?_ ?_ n).congr_of_eventuallyEq
  · exact h.mono fun _ hz => hz.2
  · rw [d _ (inside (left_mem_Icc.mpr b)),el,sin_neg,neg_neg]
    exact sn
  · rw [d _ (inside (right_mem_Icc.mpr b)),er]
    exact neg_neg_of_pos sn

end PlasmaLean.Circular.Construction.Flow
