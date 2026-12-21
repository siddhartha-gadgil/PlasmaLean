/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw

/-! # A localized strict improvement for a trace below the eikonal bound -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields Metric

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

private theorem strict_margin (D : ℝ × ℝ →L[ℝ] ℝ)
    (strict : ∀ v : ℝ × ℝ, v ≠ 0 → D v < ‖A q v‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, D v + 4*δ*‖v‖ ≤ ‖A q v‖ := by
  let S := sphere (0 : ℝ × ℝ) 1
  have ne : S.Nonempty := ⟨(1,0),by simp [S,Prod.norm_def]⟩
  let gap := fun v => ‖A q v‖ - D v
  have c : Continuous gap := (A q).continuous.norm.sub D.continuous
  obtain ⟨w,hw,low⟩ := (isCompact_sphere _ _).exists_isMinOn ne c.continuousOn
  have nw : ‖w‖ = 1 := by simpa [S,mem_sphere] using hw
  have pos : 0 < gap w := sub_pos.mpr (strict w (norm_ne_zero_iff.mp (by rw [nw]; norm_num)))
  refine ⟨gap w / 4,by positivity,?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    rw [show S = sphere (0 : ℝ × ℝ) 1 by rfl,mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have e : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have f : gap v = ‖v‖*gap u := by
    conv => lhs; rw [← e]
    simp [gap,map_smul,norm_smul,smul_eq_mul,mul_sub]
  have l := mul_le_mul_of_nonneg_left (low hu) (norm_nonneg v)
  rw [← f] at l
  change ‖v‖ * gap w ≤ ‖A q v‖ - D v at l
  linarith

theorem strict_tent_margin (ca : Continuous A) (df : DifferentiableAt ℝ F q)
    (strict : ∀ v : ℝ × ℝ, v ≠ 0 → fderiv ℝ F q v < ‖A q v‖) {ε : ℝ} (ep : 0 < ε) :
    ∃ (r δ : ℝ) (G : ℝ × ℝ → ℝ), 0 < r ∧ r < ε ∧ 0 < δ ∧ F q < G q ∧ Continuous G ∧
      (∀ x ∈ Metric.sphere q r, G x ≤ F x) ∧
      ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
        ∀ z ∈ Metric.closedBall q r, G y - G x + δ * ‖y-x‖ ≤ ‖A z (y-x)‖ := by
  let D := fderiv ℝ F q
  obtain ⟨δ,p,margin⟩ := strict_margin D strict
  have near : ∀ᶠ z in 𝓝 q, ‖A q - A z‖ < δ :=
    ((continuous_const.sub ca).norm.continuousAt).eventually
      (gt_mem_nhds (by simpa using p))
  obtain ⟨a,pa,all⟩ := nhds_basis_closedBall.mem_iff.mp
    (near.and (df.hasFDerivAt.isLittleO.bound p))
  let r := min a (ε/2)
  have pr : 0 < r := lt_min pa (half_pos ep)
  have sub : closedBall q r ⊆ closedBall q a := closedBall_subset_closedBall (min_le_left _ _)
  let G := fun x => F q + D (x-q) + δ*r - 2*δ*‖x-q‖
  refine ⟨r,δ,G,pr,(min_le_right _ _).trans_lt (half_lt_self ep),p,?_,?_,?_,?_⟩
  · simpa [G] using mul_pos p pr
  · unfold G; fun_prop
  · intro x hx
    have b : ‖F x - F q - D (x-q)‖ ≤ δ*‖x-q‖ :=
      (all (sub (sphere_subset_closedBall hx))).2
    have e : ‖x-q‖ = r := by simpa [mem_sphere,dist_eq_norm] using hx
    rw [Real.norm_eq_abs,abs_le] at b
    unfold G
    rw [← e]
    linarith [b.1]
  intro x _ y _ z hz
  have diff : ‖A q - A z‖ ≤ δ := le_of_lt (all (sub hz)).1
  have b := ((A q - A z).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right diff (norm_nonneg _))
  have bound : ‖A q (y-x)‖ - ‖A z (y-x)‖ ≤ δ * ‖y-x‖ :=
    (norm_sub_norm_le _ _).trans b
  have tri := norm_sub_norm_le (x-q) (y-q)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x y] at tri
  have h := margin (y-x)
  unfold G
  simp only [map_sub D] at h ⊢
  linarith [mul_le_mul_of_nonneg_left tri p.le]

theorem strict_tent (ca : Continuous A) (df : DifferentiableAt ℝ F q)
    (strict : ∀ v : ℝ × ℝ, v ≠ 0 → fderiv ℝ F q v < ‖A q v‖) {ε : ℝ} (ep : 0 < ε) :
    ∃ (r : ℝ) (G : ℝ × ℝ → ℝ), 0 < r ∧ r < ε ∧ F q < G q ∧
      (∀ x ∈ Metric.sphere q r, G x ≤ F x) ∧
      ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
        ∀ z ∈ Metric.closedBall q r, G y - G x ≤ ‖A z (y-x)‖ := by
  obtain ⟨r,δ,G,pr,lt,p,up,_,edge,bd⟩ := strict_tent_margin ca df strict ep
  refine ⟨r,G,pr,lt,up,edge,?_⟩
  intro x hx y hy z hz
  exact (le_add_of_nonneg_right (mul_nonneg p.le (norm_nonneg _))).trans (bd x hx y hy z hz)

end PlasmaLean.Circular.Construction.Flow
