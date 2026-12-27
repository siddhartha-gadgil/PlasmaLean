/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateMean
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationBound
public import PlasmaLean.Design.CircularMovingGraphRelColumnAngularMean

/-! # The angular commutator in L² away from zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η δ M L a : ℝ}
    {D : ℝ → (ℝ × Y) → Y → ℝ} {V : (ℝ × Y) → Y → Y} {b : ℝ × Y → Y}

open Rel.Kernel

variable {ν : Space → ℝ} {R : ℝ}

/-- The annular estimate uses differentiability only on the punctured space.
For almost touching momenta the straight segment remains outside the inner ball. -/
theorem annulus (e : 0 < η) (R : ℝ)
    (c : ∀ p : Space, p ≠ 0 → ContDiffAt ℝ 1 ν p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p : Space, 2*η ≤ ‖p‖ → ‖p‖ ≤ R →
      ∀ u : Space, ‖u‖ ≤ η → ‖ν (p-u) - ν p‖ ≤ L * ‖u‖ := by
  let S := closedBall (0:Space) (R+η) \ ball 0 η
  have k : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have n (p : Space) (h : p ∈ S) : p ≠ 0 :=
    fun a => h.2 (a.symm ▸ mem_ball_self e)
  have l : ContinuousOn (fderiv ℝ ν) S :=
    fun p h => ((c _ (n _ h)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨A,b⟩ := k.exists_bound_of_continuousOn l
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro p hp rp u hu
  have a : closedBall p η ⊆ S := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    constructor
    · rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_sub_add x p]
    rw [mem_ball_zero_iff,not_lt]
    linarith [norm_sub_norm_le p x,norm_sub_rev p x]
  have d : ∀ x ∈ closedBall p η, DifferentiableAt ℝ ν x :=
    fun _ hx => (c _ (n _ (a hx))).differentiableAt one_ne_zero
  have m := (convex_closedBall p η).norm_image_sub_le_of_norm_fderiv_le (C:=max A 0) d
    (fun x hx => le_max_of_le_left (b x (a hx))) (mem_closedBall_self e.le)
    (show p-u ∈ closedBall p η by simpa [mem_closedBall,dist_eq_norm] using hu)
  simpa using m

def angularCoeff (a : ℝ) (ν : Space → ℝ) (j : Fin 3) (δ : ℝ)
    (z : ℝ × Y) (u : Y) :=
  (ν (z.2.2-u.2) - ν z.2.2) *
    fderiv ℝ (rectangle (a*δ) δ) u (0,axisVelocity j z.2.2)

/-- The coefficient-increment estimate itself needs no radial symmetry. -/
theorem angular_increment (m : MeasurableSet K) (mf : Measurable F) (e : 0 < η)
    (i : MemLp F 2 (volume.restrict (cthickening η K)))
    (pa : 0 < a) (ha : a ≤ 1) (mn : Measurable ν)
    (c : ∀ p : Space, p ≠ 0 → ContDiffAt ℝ 1 ν p)
    (range : ∀ z ∈ K, ‖z.2.2‖ ∈ Icc (2*η) R) (j : Fin 3) :
    Vanishes K 2 (fun δ z u => angularCoeff a ν j δ z u * (F (shift z u) - F z)) := by
  obtain ⟨A,b,d⟩ := annulus e R c
  let V (z : ℝ × Y) (u : Y) : Y :=
    (ν (z.2.2-u.2) - ν z.2.2) • ((0,axisVelocity j z.2.2) : Y)
  have mv : Measurable (Function.uncurry V) := by
    have h := (axisVelocity_smooth (n:=1) j).continuous.measurable
    unfold Function.uncurry V
    fun_prop
  have l : ∀ᵐ z ∂volume.restrict K, ∀ᵐ u, ‖u‖ ≤ η → ‖V z u‖ ≤ A*|R| * ‖u‖ := by
    filter_upwards [ae_restrict_mem m] with z hz
    filter_upwards with u hu
    obtain ⟨v,w⟩ := range z hz
    unfold V
    rw [norm_smul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    have g := d _ v w u.2 ((norm_snd_le _).trans hu)
    rw [mul_right_comm A]
    exact mul_le_mul (g.trans (mul_le_mul_of_nonneg_left (norm_snd_le _) b))
      ((axisVelocity_le _ _).trans (w.trans (le_abs_self _))) (norm_nonneg _) (by positivity)
  have mem : MemLp F (↑(2:ℕ) : ℝ≥0∞) (volume.restrict (cthickening η K)) := by simpa
  apply (derivative (n:=2) (Or.inr rfl) m mf e mem pa ha mv
    (mul_nonneg b (abs_nonneg _)) l).congr
  filter_upwards with δ
  filter_upwards with z
  filter_upwards with u
  simp only [correction,V,angularCoeff,map_smul,smul_eq_mul]

/-- For a radial rate the differentiated kernel has zero mean. This proves
local strong L² convergence for the unmodified angular commutator. -/
theorem angular (m : MeasurableSet K) (mf : Measurable F) (e : 0 < η)
    (i : MemLp F 2 (volume.restrict (cthickening η K)))
    (pa : 0 < a) (ha : a ≤ 1) (mn : Measurable ν)
    (c : ∀ p : Space, p ≠ 0 → ContDiffAt ℝ 1 ν p)
    (rad : ∀ x y, ‖x‖ = ‖y‖ → ν x = ν y)
    (range : ∀ z ∈ K, ‖z.2.2‖ ∈ Icc (2*η) R) (j : Fin 3) :
    Vanishes K 2 (fun δ z u => angularCoeff a ν j δ z u * F (shift z u)) := by
  have b : AwayBound ν := fun S k n => k.exists_bound_of_continuousOn
    (fun p hp => (c p (fun eq => n (eq ▸ hp))).continuousAt.continuousWithinAt)
  apply (angular_increment m mf e i pa ha mn c range j).unsubtract
  filter_upwards [Ioo_mem_nhdsGT e] with δ d
  filter_upwards [ae_restrict_mem m] with z hz
  exact rectangle_angular_mean (x:=z.2) (mul_pos pa d.1) d.1 j
    (by linarith [(range z hz).1,d.2]) mn b rad

theorem angular_cube (m : MeasurableSet K) (mf : Measurable F) (e : 0 < η)
    (i : MemLp F 2 (volume.restrict (cthickening η K)))
    (pa : 0 < a) (ha : a ≤ 1) (α : ℝ)
    (range : ∀ z ∈ K, ‖z.2.2‖ ∈ Icc (2*η) R) (j : Fin 3) :
    Vanishes K 2 (fun δ z u =>
      angularCoeff a (fun p => α / ‖p‖^3) j δ z u * F (shift z u)) := by
  refine angular m mf e i pa ha (by fun_prop) ?_ (fun x y h => by rw [h]) range j
  intro p hp
  exact contDiffAt_const.div ((contDiffAt_id.norm ℝ hp).pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
