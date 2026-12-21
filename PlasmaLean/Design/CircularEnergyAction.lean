/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEnergyMirrors
public import PlasmaLean.Design.CircularSmoothAction

/-! # Joint smoothness of the action in energy and launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p π) {θ : ℝ}

def energyAction (x : ℝ × Plane) :=
  ∫ t in -π..π, g.length x.2.1 x.2.2 1 t * √(g.energyGap (t,x))

theorem energyAction_eq_labelAction (θ : ℝ) (z : Plane) :
    g.energyAction (2-cos θ,z) = g.labelAction θ z := rfl

theorem energyAction_smooth (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (n : ℕ) : ContDiffAt ℝ n g.energyAction (2-cos θ,0) := by
  let z : ℝ × Plane := (2-cos θ,0)
  obtain ⟨l,r,el,er,cl,cr,h⟩ := g.energy_mirrors hh hp ht
  let w := fun x : ℝ × (ℝ × Plane) => g.length x.2.2.1 x.2.2.2 1 x.1
  have roots : ∀ᶠ x in 𝓝 z,
      g.energyGap (l x,x) = 0 ∧ g.energyGap (r x,x) = 0 ∧ l x < r x :=
    h.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1.trans hx.2.2.2.1⟩
  have inside {t : ℝ} (hm : t ∈ Icc (l z) (r z)) : t ∈ Ioo (-π) π := by
    change l z = -θ at el
    change r z = θ at er
    exact ⟨by linarith [ht.2,hm.1],by linarith [ht.2,hm.2]⟩
  have cf := fun t h => g.energyGap_smooth hh hp z.1 (inside (t := t) h)
  have cw (t : ℝ) (hm : t ∈ Icc (l z) (r z)) (j : ℕ) : ContDiffAt ℝ j w (t,z) :=
    (g.length_smooth hh hp (inside hm) j).comp
      (f := fun x : ℝ × (ℝ × Plane) => (x.1,x.2.2)) (t,z) (by fun_prop)
  have pos (t : ℝ) (hm : t ∈ Ioo (l z) (r z)) : 0 < g.energyGap (t,z) :=
    (h.self_of_nhds.2.2.2.2.1 t (Ioo_subset_Icc_self (inside (Ioo_subset_Icc_self hm)))).mpr hm
  have d (t : ℝ) (hm : t ∈ Ioo (-π) π) :
      deriv (fun x => g.energyGap (x,z)) t = -sin t := by
    have a := ((g.energyGap_smooth hh hp z.1 hm 1).differentiableAt (by simp)).hasFDerivAt
    exact (a.comp_hasDerivAt (f := fun x : ℝ => (x,z)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv.trans
        (g.energyGap_derivative hh hp θ hm)
  have b := roots.self_of_nhds.2.2.le
  have sn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  apply (well_integral_smooth cl cr roots cf cw pos ?_ ?_ n).congr_of_eventuallyEq
  · filter_upwards [h] with x hx
    obtain ⟨_,_,hl,hr,gap,lo,hi⟩ := hx
    apply restrict_window lo.le hi.le (hl.trans hr).le
    intro t hm hn
    have hn' := le_of_not_gt (mt (gap t hm).mp hn)
    simp only [sqrt_eq_zero_of_nonpos hn',mul_zero]
  · rw [d _ (inside (left_mem_Icc.mpr b)),el,sin_neg,neg_neg]
    exact sn
  · rw [d _ (inside (right_mem_Icc.mpr b)),er]
    exact neg_neg_of_pos sn

end PlasmaLean.Circular.Construction.Flow
