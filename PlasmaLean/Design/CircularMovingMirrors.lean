/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJointFlow
public import PlasmaLean.Theory.Circular.MovingRoot

/-! # Smooth continuation of the two mirror points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) {t : ℝ}

def well (θ : ℝ) (x : ℝ × Plane) := 2-cos θ-g.strength x.2.1 x.2.2 1 x.1

include hh hp in
theorem well_smooth (θ : ℝ) (ht : t ∈ Ioo (-π) π) (n : ℕ) :
    ContDiffAt ℝ n (g.well θ) (t,0) :=
  contDiffAt_const.sub (g.strength_smooth hh hp ht n)

include hp in
theorem well_axis (θ : ℝ) (ht : t ∈ Icc (-π) π) : g.well θ (t,0) = cos t-cos θ := by
  have hs := (g.base hp 0 0 t ht).1
  simp only [strength,ray,Prod.mk_zero_zero,smul_zero] at hs
  simp only [well,strength,ray,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero,smul_zero,hs]
  ring

include hh hp in
theorem well_derivative (θ : ℝ) (ht : t ∈ Ioo (-π) π) :
    fderiv ℝ (g.well θ) (t,0) (1,0) = -sin t := by
  have h := ((g.well_smooth hh hp θ ht 1).differentiableAt (by simp)).hasFDerivAt
  have d := h.comp_hasDerivAt (f := fun x : ℝ => (x,(0:Plane))) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:Plane)))
  apply d.unique
  apply ((Real.hasDerivAt_cos t).sub_const (cos θ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact g.well_axis hp θ (Ioo_subset_Icc_self hx)

include hh hp in
theorem moving_mirrors {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    ∃ l r : Plane → ℝ, l 0 = -θ ∧ r 0 = θ ∧
      (∀ n : ℕ, ContDiffAt ℝ n l 0) ∧ (∀ n : ℕ, ContDiffAt ℝ n r 0) ∧
      ∀ᶠ z in 𝓝 (0:Plane), g.Mirrors θ z.1 z.2 1 (l z) (r z) ∧
        g.labelAction θ z = ∫ t in l z..r z, g.length z.1 z.2 1 t * √(g.well θ (t,z)) := by
  have left : -θ ∈ Ioo (-π) π := ⟨neg_lt_neg ht.2, by linarith [ht.1,Real.pi_pos]⟩
  have right : θ ∈ Ioo (-π) π := ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
  have sn := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  obtain ⟨l,hl,cl,el⟩ := moving_root (g.well_smooth hh hp θ left)
    (by rw [g.well_axis hp θ (Ioo_subset_Icc_self left), cos_neg, sub_self])
    (by rw [g.well_derivative hh hp θ left,sin_neg,neg_neg]; exact sn)
  obtain ⟨r,hr,cr,er⟩ := moving_root (g.well_smooth hh hp θ right)
    (by rw [g.well_axis hp θ (Ioo_subset_Icc_self right), sub_self])
    (by rw [g.well_derivative hh hp θ right]; exact neg_ne_zero.mpr sn)
  have lo : ∀ᶠ z in 𝓝 (0:Plane), l z ∈ Ioo (-π) 0 :=
    (cl 0).continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      rw [hl]; exact ⟨left.1,neg_lt_zero.mpr ht.1⟩))
  have hi : ∀ᶠ z in 𝓝 (0:Plane), r z ∈ Ioo 0 π :=
    (cr 0).continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hr]; exact ht))
  refine ⟨l,r,hl,hr,cl,cr,?_⟩
  filter_upwards [g.launch_mirrors hh hp ht,el,er,lo,hi] with z h zl zr ll rr
  obtain ⟨a,b,m,val⟩ := h
  have ends (x : ℝ) (hx : x ∈ Icc (-π) π) (hz : g.well θ (x,z) = 0) :
      x = a ∨ x = b := by
    have eq : 2-cos θ = g.strength z.1 z.2 1 x := sub_eq_zero.mp hz
    have inside : x ∈ Icc a b := by
      by_contra hn
      exact ((m.2.2.2.2.2.2.2.2.2 x hx).mpr hn).ne eq
    rcases inside.1.eq_or_lt with ha|ha
    · exact Or.inl ha.symm
    rcases inside.2.eq_or_lt with hb|hb
    · exact Or.inr hb
    exact False.elim (((m.2.2.2.2.2.2.2.2.1 x hx).mpr ⟨ha,hb⟩).ne eq.symm)
  have la : l z = a := (ends _ ⟨ll.1.le,by linarith [ll.2,Real.pi_pos]⟩ zl).resolve_right
    (by linarith [ll.2,m.2.2.1])
  have rb : r z = b := (ends _ ⟨by linarith [rr.1,Real.pi_pos],rr.2.le⟩ zr).resolve_left
    (by linarith [rr.1,m.2.1])
  rw [la,rb]
  exact ⟨m,val⟩

end PlasmaLean.Circular.Construction.Flow
