/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRegularStrip
public import PlasmaLean.Design.CircularFraction

/-! # Collisionless first contact for a compact regular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

/-- Regularity, nonvanishing and tangency are tested only on the zero set.
The defining function is arbitrary up to these hypotheses. -/
theorem regular_fraction {β a : ℝ} {B : Vec3 → Vec3}
    {r : Vec3 → ℝ} {U W : Set Vec3}
    (ha : a ≠ 0) (cr : Continuous r)
    (hk : IsCompact {y | 0 ≤ r y}) (hw : IsOpen W) (sub : {y | 0 ≤ r y} ⊆ W)
    (hb : ContDiffOn ℝ 1 B W)
    (hr : ∀ y, r y = 0 → ContDiffAt ℝ 2 r y)
    (reg : ∀ y, r y = 0 → fderiv ℝ r y ≠ 0)
    (nz : ∀ y, r y = 0 → B y ⬝ᵥ B y ≠ 0)
    (tan : ∀ y, r y = 0 → fderiv ℝ r y (B y) = 0)
    (pb : 0 < β) (op : IsOpen U) (ne : U.Nonempty) (birth : ∀ x ∈ U, 0 ≤ r x)
    : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L →
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, 0 ≤ r (position (φ t x)) →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) B (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ H : ℝ, 0 ≤ H → ∀ energy : Bool,
    0 < (ensemble (weight β energy)).real (position ⁻¹' U) ∧
    (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ hits (fun x t => r (position (φ t x))) H) /
      (ensemble (weight β energy)).real (position ⁻¹' U) ≤ K*(1+H)/L := by
  obtain ⟨w,k,C,pw,pk,data,near,strip⟩ := regular_strip cr hk hr reg
    (fun y h => hb.continuousOn.continuousAt (hw.mem_nhds (sub h.ge))) nz
  let d := fun y => k * r y
  have pos (y) : 0 ≤ d y ↔ 0 ≤ r y := mul_nonneg_iff_of_pos_left pk
  have zero (y) : d y = 0 ↔ r y = 0 := by simp [d,pk.ne']
  have eq : {y | 0 ≤ d y} = {y | 0 ≤ r y} := Set.ext pos
  have small (y) (hy : d y ∈ Icc 0 (k*w)) : r y ∈ Icc 0 w :=
    ⟨(pos y).mp hy.1,(mul_le_mul_iff_right₀ pk).mp hy.2⟩
  have cd (y) (hy : d y ∈ Icc 0 (k*w)) : ContDiffAt ℝ 2 d y :=
    contDiffAt_const.mul (data y (small y hy)).1
  let V := max (volume.real U) (C*5/k)
  have thin : ∀ z : ℝ, 0 < z → 5*z ≤ k*w → volume.real (d ⁻¹' Icc 0 (5*z)) ≤ V*z := by
    intro z pz hz
    have e : d ⁻¹' Icc 0 (5*z) = r ⁻¹' Icc 0 (5*z/k) := by
      ext y
      simp only [mem_preimage,mem_Icc,pos,le_div_iff₀ pk]
      rw [mul_comm (r y)]
    rw [e]
    calc
      _ ≤ C*(5*z/k) := strip _ (by positivity) ((div_le_iff₀ pk).mpr
        (by rwa [mul_comm w]))
      _ = C*5/k*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) pz.le
  have tangent (y) (hy : d y = 0) : B y ⬝ᵥ normal d y = 0 := by
    have h := (zero y).mp hy
    have der := (hr y h).differentiableAt (by norm_num)
    rw [normal_dot, show fderiv ℝ d y = k • fderiv ℝ r y from
      (der.hasFDerivAt.const_smul k).fderiv]
    simp [tan y h]
  have result := cell_fraction (n := normal d) (r := d) ha (mul_pos pk pw)
    (continuous_const.mul cr) (eq.symm ▸ hk) hw (by rwa [eq]) hb
    (fun y hy => normal_c1 (cd y hy)) (fun y hy => (data y (small y hy)).2)
    (fun y hy => ⟨_,((cd y hy).differentiableAt (by norm_num)).hasFDerivAt,
      fun u => (normal_dot d y u).symm⟩) tangent
    (fun y hy => by
      obtain ⟨z,hz,dist⟩ := near y (small y hy)
      exact ⟨z,(zero z).mpr hz,dist⟩) pb op ne (le_max_left _ _)
    (fun x h => (pos x).mpr (birth x h)) thin
  have neg (y) : d y ≤ 0 ↔ r y ≤ 0 := by
    simpa only [mul_zero] using (show k*r y ≤ k*0 ↔ r y ≤ 0 from mul_le_mul_iff_right₀ pk)
  simpa only [hits,pos,neg] using result

end PlasmaLean.Circular.Liouville
