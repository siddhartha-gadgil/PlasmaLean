/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitJacobian

/-! # Integer and endpoint bounds for dyadic products on compact sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {n k l : ℕ} {K : Set Space} {f : ℕ → Space → E} {g : ℕ → Space → F} {u : ℕ → Space → G}

/-- The last order uses square summability. Lower orders use integer estimates. -/
structure DyCost (n k : ℕ) (K : Set Space) (f : ℕ → Space → E) : Prop where
  cont : ∀ j, Continuous (f j)
  low : k ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ j, (∫ x in K, ‖f j x‖^2) ≤ B * (dyStep j^k)^2
  top : k = n+1 → Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * (∫ x in K, ‖f j x‖^2))

theorem DyCost.add {g : ℕ → Space → E} (hK : IsCompact K)
    (a : DyCost n k K f) (b : DyCost n k K g) :
    DyCost n k K (fun j x => f j x + g j x) := by
  have c j := (a.cont j).add (b.cont j)
  have e j : (∫ x in K, ‖f j x + g j x‖^2) ≤
      2 * ((∫ x in K, ‖f j x‖^2) + (∫ x in K, ‖g j x‖^2)) := by
    have i := ((a.cont j).norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK
    have r := ((b.cont j).norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK
    change IntegrableOn (fun x => ‖f j x‖^2) K volume at i
    change IntegrableOn (fun x => ‖g j x‖^2) K volume at r
    rw [← integral_add i r, ← integral_const_mul]
    apply integral_mono (((c j).norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK)
      ((i.add r).const_mul _)
    intro x
    simp only [Pi.pow_apply,Pi.add_apply]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f j x) (g j x)) 2,
      sq_nonneg (‖f j x‖-‖g j x‖)]
  refine ⟨c,fun hk => ?_,fun hk => ?_⟩
  · obtain ⟨B,p,l⟩ := a.low hk
    obtain ⟨C,q,m⟩ := b.low hk
    exact ⟨2*(B+C),by positivity,fun j => (e j).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (l j) (m j)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))⟩
  · apply (((a.top hk).add (b.top hk)).mul_left 2).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    intro j
    rw [← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e j) (by positivity)

theorem DyCost.mixed (hK : IsCompact K) (a : DyCost n k K f)
    (cu : ∀ j, Continuous (u j)) {C : ℝ} (h : ∀ j, ∀ x ∈ K,
      ‖u j x‖ ≤ C * dyStep j^l * ‖f j x‖) : DyCost n (k+l) K u := by
  have e j : (∫ x in K, ‖u j x‖^2) ≤ (C * dyStep j^l)^2 * ∫ x in K, ‖f j x‖^2 := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (((cu j).norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK)
      ((((a.cont j).norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK).const_mul _)
      hK.measurableSet
    intro x hx
    simp only [Pi.pow_apply]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j x hx) 2
  have b (hk : k ≤ n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ x in K, ‖u j x‖^2) ≤ B * (dyStep j^(k+l))^2 := by
    obtain ⟨B,p,r⟩ := a.low hk
    exact ⟨C^2*B,by positivity,fun j => (e j).trans
      ((mul_le_mul_of_nonneg_left (r j) (sq_nonneg _)).trans_eq (by rw [pow_add]; ring))⟩
  refine ⟨cu,fun hk => b (by omega),fun hk => ?_⟩
  by_cases hl : l = 0
  · subst l
    apply ((a.top (by omega)).mul_left (C^2)).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    intro j
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using e j) (by positivity)
  obtain ⟨B,p,r⟩ := b (by omega)
  have s : SquareSteps n (fun j => √B * dyStep j^(n+1)) := by
    apply SquareSteps.of_power (C := √B)
    intro j
    have pp := dyStep_pos j
    exact Real.norm_of_nonneg (by positivity) |>.le
  apply s.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  intro j
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt p,← hk]
  exact r j

theorem DyCost.of_le (hK : IsCompact K) (a : DyCost n k K f)
    (cu : ∀ j, Continuous (u j)) {C : ℝ} (h : ∀ j, ∀ x ∈ K, ‖u j x‖ ≤ C * ‖f j x‖) :
    DyCost n k K u := a.mixed (l := 0) (C := C) hK cu (by simpa using h)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- A discrete Leibniz principle with an arbitrary dyadic cost order. -/
theorem DyCost.product (hK : IsCompact K) (m : ℕ) (M : E →L[ℝ] F →L[ℝ] G)
    (A : ℕ → Space → ℝ → E) (v : ℕ → Space → ℝ → F)
    (p : ∀ a b : ℕ, a+b=m → DyCost n k K (fun j x =>
      M (Δ_[dyStep j] ^[a] (A j x) 0) (Δ_[dyStep j] ^[b] (v j x) (a • dyStep j)))) :
    DyCost n k K (fun j x => Δ_[dyStep j] ^[m] (fun t => M (A j x t) (v j x t)) 0) := by
  induction m generalizing A v with
  | zero => simpa using p 0 0 rfl
  | succ m ih =>
    have x := ih A (fun j x => Δ_[dyStep j] (v j x)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p a (b+1) (by omega))
    have y := ih (fun j x => Δ_[dyStep j] (A j x)) (fun j x t => v j x (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p (a+1) b (by omega))
    have eq (j) (z) : Δ_[dyStep j] (fun t => M (A j z t) (v j z t)) =
        (fun t => M (A j z t) (Δ_[dyStep j] (v j z) t)) +
        (fun t => M (Δ_[dyStep j] (A j z) t) (v j z (t+dyStep j))) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,map_sub,sub_apply]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add hK y

/-- Uniform bounds for low differences of a spatial family. -/
def UniformStep (k : ℕ) (K : Set Space) (f : ℕ → Space → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ x ∈ K, ‖f j x‖ ≤ C * dyStep j ^ k

/-- A bilinear term with one uniformly controlled factor. -/
theorem DyCost.bilinear (hK : IsCompact K) (M : E →L[ℝ] F →L[ℝ] G)
    (a : DyCost n k K f) (b : DyCost n l K g)
    (r : UniformStep k K f ∨ UniformStep l K g) :
    DyCost n (k+l) K (fun j x => M (f j x) (g j x)) := by
  have c (j) : Continuous (fun x => M (f j x) (g j x)) :=
    (M.continuous.comp (a.cont j)).clm_apply (b.cont j)
  rcases r with ⟨C,_,h⟩ | ⟨C,_,h⟩
  · rw [add_comm]
    apply b.mixed hK c (C := ‖M‖*C)
    intro j x hx
    rw [mul_assoc ‖M‖]
    exact (M.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h j x hx) (norm_nonneg M)) (norm_nonneg _))
  · apply a.mixed hK c (C := ‖M‖*C)
    intro j x hx
    exact (M.le_opNorm₂ _ _).trans
      ((mul_le_mul_of_nonneg_left (h j x hx) (by positivity : 0 ≤ ‖M‖ * ‖f j x‖)).trans_eq
        (by ring))
