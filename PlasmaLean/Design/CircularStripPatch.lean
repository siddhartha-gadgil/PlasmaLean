/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLocalChart
public import PlasmaLean.Design.CircularSlab

/-! # Local strip volume and distance from a regular defining function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Set Filter MeasureTheory Matrix Topology

theorem strip_patch {r : Vec3 → ℝ} {P : Vec3 → Prop} {x : Vec3}
    (hx : r x = 0) (hr : ContDiffAt ℝ 1 r x) (reg : fderiv ℝ r x ≠ 0)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (s : Set Vec3) (K C : ℝ), s ∈ 𝓝 x ∧
      (∀ y ∈ s, P y) ∧ (∀ y ∈ s, 0 ≤ r y → ∃ z, r z = 0 ∧ dist y z ≤ K*r y) ∧
      ∀ h : ℝ, 0 < h → volume.real (s ∩ r ⁻¹' Icc 0 h) ≤ C*h := by
  obtain ⟨i,F,G,K,eq,cf,left,right,t,nt,lip⟩ := regular_chart hr reg
  let Z : Vec3 → Vec3 := fun y => Function.update (F y) i 0
  have cz : ContinuousAt Z x := by
    rw [continuousAt_pi]
    intro j
    by_cases h : j = i
    · simp only [Z,h,Function.update_self]
      exact continuousAt_const
    · simp only [Z,Function.update_of_ne h]
      exact continuousAt_pi.mp cf j
  have tz : Tendsto Z (𝓝 x) (𝓝 (F x)) := by
    have e : Z x = F x := by
      unfold Z
      rw [← hx,← eq x,Function.update_eq_self]
    exact e ▸ (show Tendsto Z (𝓝 x) (𝓝 (Z x)) from cz)
  let s := {y | P y ∧ G (F y) = y ∧ F y ∈ Metric.ball (F x) 1 ∧
    F y ∈ t ∧ Z y ∈ t ∧ F (G (Z y)) = Z y}
  have ns : s ∈ 𝓝 x := hp.and (left.and ((cf.eventually
    (Metric.ball_mem_nhds _ one_pos)).and ((cf.eventually nt).and
      ((tz.eventually nt).and (tz.eventually right)))))
  have bd : Bornology.IsBounded (F '' s) :=
    (Metric.isBounded_ball (x := F x) (r := 1)).subset
      (image_subset_iff.mpr fun _ h => h.2.2.1)
  have inc : F '' s ⊆ t := image_subset_iff.mpr fun _ h => h.2.2.2.1
  obtain ⟨C,vol⟩ := slab_bound i (lip.mono inc) (fun _ h => h.2.1) bd eq
  refine ⟨s,K,C,ns,fun _ h => h.1,?_,vol⟩
  intro y hy h
  obtain ⟨_,l,_,u,v,e⟩ := hy
  refine ⟨G (Z y),by rw [← eq,e]; exact Function.update_self ..,?_⟩
  have d : dist (F y) (Z y) ≤ r y := by
    rw [dist_pi_le_iff h]
    intro j
    by_cases a : j = i
    · simp [a,Z,eq,abs_of_nonneg h]
    · simpa [Z,Function.update_of_ne a] using h
  have est := (lip.dist_le_mul _ u _ v).trans (mul_le_mul_of_nonneg_left d K.coe_nonneg)
  rwa [l] at est

end PlasmaLean.Circular.Lorentz
