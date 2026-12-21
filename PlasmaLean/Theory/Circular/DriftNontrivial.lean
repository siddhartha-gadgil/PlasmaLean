/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.WellSmooth
public import PlasmaLean.Theory.Circular.ActionPulse

/-! # Strictly concave peaks have nonstationary nearby drift returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A negative Hessian forces nonzero differential away from the center. -/
theorem differential_off_center {J : E → ℝ} {z c : E} {R : ℝ}
    (hc : ‖c‖ < R) (hz : ‖z‖ < R) (ne : z ≠ c) (crit : fderiv ℝ J c = 0)
    (neg : ∀ w : E, ‖w‖ < R → ∀ v : E, v ≠ 0 →
      fderiv ℝ (fderiv ℝ J) w v v < 0) : fderiv ℝ J z ≠ 0 := by
  let v := z-c
  have nv : v ≠ 0 := sub_ne_zero.mpr ne
  let L := fun t : ℝ => c+t • v
  let D := fderiv ℝ J
  let F := fun t => D (L t) v
  have b (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖L t‖ < R := by
    have a : L t = (1-t) • c + t • z := by unfold L v; module
    rw [a]
    have e := norm_add_le ((1-t) • c) (t • z)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at e
    apply e.trans_lt
    by_cases he : t = 1
    · simpa [he] using hz
    nlinarith [mul_lt_mul_of_pos_left hc (sub_pos.mpr (lt_of_le_of_ne ht.2 he)),
      mul_le_mul_of_nonneg_left hz.le ht.1]
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (fderiv ℝ D (L t) v v) t := by
    have hd : DifferentiableAt ℝ D (L t) := by
      by_contra h
      have e : fderiv ℝ D (L t) v v < 0 := neg _ (b t ht) _ nv
      simp [fderiv_zero_of_not_differentiableAt h] at e
    have dl : HasDerivAt L v t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add c
    simpa [F,Function.comp_def] using
      (hd.hasFDerivAt.comp_hasDerivAt _ dl).clm_apply (hasDerivAt_const t v)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F
    (fun t => fderiv ℝ D (L t) v v) zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  have n : fderiv ℝ D (L t) v v < 0 := neg _ (b t (Ioo_subset_Icc_self ht)) _ nv
  intro e
  rw [eq] at n
  simp [F,D,L,v,crit,e] at n

/-- A nonzero averaged slope gives actual nonidentity at each fixed
off-critical launch for all sufficiently small nonzero scales. -/
theorem nontrivial_return {F : ℝ × ℝ × (ℝ × ℝ) → ℝ × ℝ} {x : ℝ × (ℝ × ℝ)}
    {ρ κ : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (cf : DifferentiableAt ℝ F (0,x)) (base : F (0,x) = x.2)
    (av : fderiv ℝ F (0,x) (1,0) = (ρ⁻¹*(κ*D (0,1)),ρ⁻¹ * -(κ*D (1,0))))
    (hr : ρ ≠ 0) (hk : κ ≠ 0) (nd : D ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), F (ε,x) ≠ x.2 := by
  have ne : fderiv ℝ F (0,x) (1,0) ≠ 0 := by
    rw [av]
    intro h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    simp [hr,hk] at e₁ e₂
    apply nd
    apply ContinuousLinearMap.ext
    intro z
    have e : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
    conv => lhs; rw [e,map_add,map_smul,map_smul,e₁,e₂]
    simp
  have lim := hasDerivAt_iff_tendsto_slope.mp (cf.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ x)))
  filter_upwards [lim.eventually (eventually_ne_nhds ne)] with ε he
  intro eq
  apply he
  simp [slope_def_module,base,eq]

end PlasmaLean.Circular
