/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMoment
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCompact

/-! # Uniform characteristic estimates on stopped currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric

structure Prefix (J : ℝ × ℝ → Space) (t A B : ℝ) : Prop where
  continuous : Continuous J
  size : ∀ s ∈ Icc 0 t, ∀ x, ‖J (s,x)‖ ≤ A
  slope : ∀ σ j, Mode σ j → ∀ s ∈ Icc 0 t, ∀ x, ∃ d : ℝ,
    HasDerivAt (fun y => driven σ (fun z => J z j) (s,y)) d x ∧ ‖d‖ ≤ B

variable {J : ℝ × ℝ → Space} {t A B σ : ℝ} {j : Fin 3}

theorem Prefix.ray_bound (p : Prefix J t A B) {s u : ℝ} (hs : s ∈ Icc 0 t)
    (hu : u ∈ Icc 0 t) (σ x : ℝ) (j : Fin 3) :
    dist (driven σ (fun z => J z j) (s,x+σ*s)) (driven σ (fun z => J z j) (u,x+σ*u))
      ≤ A * dist s u := by
  let f := fun v => J (v,x+σ*v) j
  have c : Continuous f := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
    (p.continuous.comp (by fun_prop : Continuous (fun v => (v,x+σ*v))))
  have l : uIcc u s ⊆ Icc 0 t := uIcc_subset_Icc hu hs
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=s) (C:=A)
    (f:=f) (fun v hv => (PiLp.norm_apply_le (J (v,x+σ*v)) j).trans
      (p.size v (l (uIoc_subset_uIcc hv)) _))
  rw [driven_on σ x _ hs.1,driven_on σ x _ hu.1,dist_neg_neg,dist_eq_norm_sub,Real.dist_eq]
  rw [← intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at b
  exact b

theorem Prefix.mode_bound (p : Prefix J t A B) (pa : 0 ≤ A) (pb : 0 ≤ B)
    (w : Mode σ j) (a b : ℝ × ℝ) (ha : a.1 ∈ Icc 0 t) (hb : b.1 ∈ Icc 0 t) :
    dist (driven σ (fun z => J z j) a) (driven σ (fun z => J z j) b)
      ≤ (A+B*2) * dist a b := by
  let x := a.2 - σ*a.1
  have l := p.ray_bound ha hb σ x j
  rw [show x+σ*a.1 = a.2 by unfold x;ring] at l
  refine (dist_triangle _ _ _).trans (add_le_add (d:=B * ‖x+σ*b.1-b.2‖) l ?_ |>.trans ?_)
  · rw [dist_eq_norm_sub]
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f:=fun y => driven σ (fun z => J z j) (b.1,y)) (C:=B)
      (fun y _ => (p.slope σ j w _ hb y).choose_spec.1.differentiableAt)
      (fun y _ => by
        obtain ⟨d,d₁,d₂⟩ := p.slope σ j w _ hb y
        rwa [d₁.deriv])
      (mem_univ b.2) (mem_univ (x+σ*b.1))
  rw [add_mul,mul_assoc]
  have fst : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  have snd : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
  apply add_le_add (mul_le_mul_of_nonneg_left (fst) pa)
  apply mul_le_mul_of_nonneg_left _ pb
  rw [show x+σ*b.1-b.2 = (a.2-b.2)-σ*(a.1-b.1) by unfold x; ring,two_mul]
  have u : |σ| ≤ 1 := by rcases w with e|⟨e,_⟩ <;> simp [e]
  refine (norm_sub_le _ _).trans (add_le_add ((dist_eq_norm_sub a.2 b.2) ▸ snd) ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans ((dist_eq_norm_sub a.1 b.1) ▸ fst)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
