/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMirrors

/-! # Smooth continuation of mirror points in energy and launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) {t : ℝ}

def energyGap (x : ℝ × (ℝ × Plane)) := x.2.1 - g.strength x.2.2.1 x.2.2.2 1 x.1

include hh hp in
theorem energyGap_smooth (E : ℝ) (ht : t ∈ Ioo (-π) π) (n : ℕ) :
    ContDiffAt ℝ n g.energyGap (t,E,0) :=
  contDiffAt_snd.fst.sub ((g.strength_smooth hh hp ht n).comp
    (f := fun x : ℝ × (ℝ × Plane) => (x.1,x.2.2)) (t,E,0) (by fun_prop))

include hh hp in
theorem energyGap_derivative (θ : ℝ) (ht : t ∈ Ioo (-π) π) :
    fderiv ℝ g.energyGap (t,2-cos θ,0) (1,0) = -sin t := by
  have h := ((g.energyGap_smooth hh hp (2-cos θ) ht 1).differentiableAt (by simp)).hasFDerivAt
  have d := h.comp_hasDerivAt (f := fun x : ℝ => (x,2-cos θ,(0:Plane))) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (2-cos θ,(0:Plane))))
  apply d.unique
  apply ((Real.hasDerivAt_cos t).sub_const (cos θ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact g.well_axis hp θ (Ioo_subset_Icc_self hx)

include hh hp in
theorem energy_mirrors {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    let z : ℝ × Plane := (2-cos θ,0)
    ∃ l r : ℝ × Plane → ℝ, l z = -θ ∧ r z = θ ∧
      (∀ n : ℕ, ContDiffAt ℝ n l z) ∧ (∀ n : ℕ, ContDiffAt ℝ n r z) ∧
      ∀ᶠ x in 𝓝 z, g.energyGap (l x,x) = 0 ∧ g.energyGap (r x,x) = 0 ∧
        l x < 0 ∧ 0 < r x ∧
        (∀ t ∈ Icc (-π) π, 0 < g.energyGap (t,x) ↔ t ∈ Ioo (l x) (r x)) ∧
        -π < l x ∧ r x < π := by
  intro z
  let S := fun (x : ℝ × Plane) t => g.strength x.2.1 x.2.2 1 t + (2-cos θ-x.1)
  have close (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (-π) π,
        |S x t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S x) d t ∧ |d - sin t| < δ := by
    have ce : ∀ᶠ x in 𝓝 z, |2-cos θ-x.1| < δ/2 :=
      (show ContinuousAt (fun x : ℝ × Plane => |2-cos θ-x.1|) z by fun_prop).eventually
        (gt_mem_nhds (by simp [z,hd]))
    have cz : Tendsto Prod.snd (𝓝 z) (𝓝 (0:Plane)) := continuous_snd.continuousAt
    filter_upwards [ce,cz.eventually (g.near_launch hh hp (δ/2) (by positivity))] with x hx h t ht'
    obtain ⟨v,d,dd,err⟩ := h t ht'
    have eq : S x = fun t => ‖field p (t,g.u x.2 t)‖ + (2-cos θ-x.1) := by
      funext t
      simp [S,strength,ray]
    rw [eq]
    refine ⟨?_,d,dd.add_const _,by linarith⟩
    rw [abs_lt] at v hx ⊢
    constructor <;> linarith
  have left : -θ ∈ Ioo (-π) π := ⟨neg_lt_neg ht.2, by linarith [ht.1,Real.pi_pos]⟩
  have right : θ ∈ Ioo (-π) π := ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
  have sn := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  obtain ⟨l,hl,cl,el⟩ := moving_root (g.energyGap_smooth hh hp (2-cos θ) left)
    (by change g.well θ (_,0) = 0; rw [g.well_axis hp θ (Ioo_subset_Icc_self left), cos_neg, sub_self])
    (by rw [g.energyGap_derivative hh hp θ left,sin_neg,neg_neg]; exact sn)
  obtain ⟨r,hr,cr,er⟩ := moving_root (g.energyGap_smooth hh hp (2-cos θ) right)
    (by change g.well θ (_,0) = 0; rw [g.well_axis hp θ (Ioo_subset_Icc_self right), sub_self])
    (by rw [g.energyGap_derivative hh hp θ right]; exact neg_ne_zero.mpr sn)
  have lo : ∀ᶠ x in 𝓝 z, l x ∈ Ioo (-π) 0 :=
    (cl 0).continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      rw [hl]; exact ⟨left.1,neg_lt_zero.mpr ht.1⟩))
  have hi : ∀ᶠ x in 𝓝 z, r x ∈ Ioo 0 π :=
    (cr 0).continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hr]; exact ht))
  refine ⟨l,r,hl,hr,cl,cr,?_⟩
  filter_upwards [simple_well_persistence ht close,el,er,lo,hi] with x h zl zr ll rr
  obtain ⟨a,b,_,ha,hb,_,_,_,_,_,inside,outside⟩ := h
  have ends (u : ℝ) (hu : u ∈ Icc (-π) π) (hz : g.energyGap (u,x) = 0) :
      u = a ∨ u = b := by
    have eq : 2-cos θ = S x u := by unfold energyGap at hz; unfold S; linarith
    have inab : u ∈ Icc a b := by
      by_contra hn
      exact ((outside u hu).mpr hn).ne eq
    rcases inab.1.eq_or_lt with h|h
    · exact Or.inl h.symm
    rcases inab.2.eq_or_lt with h'|h'
    · exact Or.inr h'
    exact False.elim (((inside u hu).mpr ⟨h,h'⟩).ne eq.symm)
  have la : l x = a := (ends _ ⟨ll.1.le,by linarith [ll.2,Real.pi_pos]⟩ zl).resolve_right
    (by linarith [ll.2])
  have rb : r x = b := (ends _ ⟨by linarith [rr.1,Real.pi_pos],rr.2.le⟩ zr).resolve_left
    (by linarith [rr.1])
  refine ⟨zl,zr,ll.2,rr.1,?_,ll.1,rr.2⟩
  intro u hu
  rw [la,rb,← inside u hu]
  unfold S energyGap
  constructor <;> intro h <;> linarith

end PlasmaLean.Circular.Construction.Flow
