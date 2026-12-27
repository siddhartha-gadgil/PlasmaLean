/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSource
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariation

/-! # Joint Lipschitz calculus for the direct physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Direct

abbrev Expr := Cell → Space → ℝ → ℝ

def Good (C : ℝ) (g : Expr) :=
  ∃ B : ℝ, 0 ≤ B ∧
    (∀ u p z, |z| ≤ C → |g u p z| ≤ B) ∧
    ∀ u v p q z w, |z| ≤ C → |w| ≤ C →
      |g u p z - g v q w| ≤ B * (‖u-v‖ + ‖p-q‖ + |z-w|)

namespace Good

variable {C : ℝ} {f g : Expr}

theorem add (a : Good C f) (b : Good C g) : Good C (fun u p z => f u p z + g u p z) := by
  obtain ⟨A,p,h,l⟩ := a
  obtain ⟨B,q,j,k⟩ := b
  refine ⟨A+B,by positivity,fun u x z m => (abs_add_le _ _).trans
    (add_le_add (h u x z m) (j u x z m)),?_⟩
  intro u v x y z w m n
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (l u v x y z w m n) (k u v x y z w m n))

theorem sub (a : Good C f) (b : Good C g) : Good C (fun u p z => f u p z - g u p z) := by
  obtain ⟨A,p,h,l⟩ := a
  obtain ⟨B,q,j,k⟩ := b
  refine ⟨A+B,by positivity,fun u x z m => (abs_sub _ _).trans
    (add_le_add (h u x z m) (j u x z m)),?_⟩
  intro u v x y z w m n
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (l u v x y z w m n) (k u v x y z w m n))

theorem mul (a : Good C f) (b : Good C g) : Good C (fun u p z => f u p z * g u p z) := by
  obtain ⟨A,p,h,l⟩ := a
  obtain ⟨B,q,j,k⟩ := b
  refine ⟨A*B+A*B,by positivity,?_,?_⟩
  · intro u x z m
    rw [abs_mul]
    exact (mul_le_mul (h u x z m) (j u x z m) (abs_nonneg _) p).trans
      (le_add_of_nonneg_right (by positivity))
  intro u v x y z w m n
  rw [show f u x z * g u x z - f v y w * g v y w =
    f u x z * (g u x z-g v y w) + (f u x z-f v y w)*g v y w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (h u x z m) (k u v x y z w m n) (abs_nonneg _) p)
    (mul_le_mul (l u v x y z w m n) (j v y w n) (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem density (C : ℝ) : Good C (fun _ _ z => z) := by
  refine ⟨max C 1,le_trans zero_le_one (le_max_right ..),
    fun _ _ _ h => h.trans (le_max_left ..),?_⟩
  intro u v p q z w _ _
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ ‖u-v‖ + ‖p-q‖)).trans
    (le_mul_of_one_le_left (by positivity) (le_max_right ..))

theorem scalar {g : ℝ → Cell → ℝ} (a : Reg g) : Good C (fun u _ _ => g 0 u) := by
  obtain ⟨B,b⟩ := a.size
  obtain ⟨A,l⟩ := a.lip
  refine ⟨B+A,by positivity,fun u _ _ _ => ?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (b 0 u).trans (le_add_of_nonneg_right (by positivity))
  intro u v p q z w _ _
  rw [← Real.norm_eq_abs]
  exact ((l 0).norm_sub_le u v).trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
    (by exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right
      (abs_nonneg _))) (norm_nonneg _) (by positivity))


theorem rate {a : Block} (r : Rate a 1) : Good C (fun u _ _ => r.val 0 u) :=
  scalar (g:=r.val) ⟨r.joint,⟨r.L,r.lip⟩,r.max,fun t u =>
    (Real.norm_of_nonneg (r.bound t u).1).le.trans (r.bound t u).2⟩

theorem compact_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    (h : ContDiff ℝ 1 f) (s : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖f x‖ ≤ B) ∧ ∀ x y, ‖f x-f y‖ ≤ B*‖x-y‖ := by
  obtain ⟨A,a⟩ := h.continuous.bounded_above_of_compact_support s
  obtain ⟨D,d⟩ := (h.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (s.fderiv ℝ).norm
  refine ⟨max A D,le_trans (abs_nonneg _) ((a 0).trans (le_max_left ..)),
    fun x => by rw [Real.norm_eq_abs]; exact (a x).trans (le_max_left ..),?_⟩
  intro x y
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.differentiable one_ne_zero x)
    (fun x _ => (le_abs_self _).trans ((d x).trans (le_max_right ..)))
    (mem_univ y) (mem_univ x)

theorem spatial {f : Space → ℝ} (h : ContDiff ℝ 1 f) (s : HasCompactSupport f) :
    Good C (fun _ p _ => f p) := by
  obtain ⟨B,p,b,l⟩ := compact_bound h s
  refine ⟨B,p,fun _ x _ _ => by rw [← Real.norm_eq_abs]; exact b x,?_⟩
  intro u v x y z w _ _
  rw [← Real.norm_eq_abs]
  exact (l x y).trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
    (norm_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))) p)

theorem slot (i j : Fin 6) (h : Good C f) :
    Good C (fun u p z => place j (fun x => f u x z) (i,p)) := by
  by_cases e : i = j
  · simpa [place,e] using h
  simp only [place, e, ite_false]
  exact ⟨0,le_rfl,by simp,by simp⟩

theorem collision (P : Parameters) (i : Fin 6) {k : Space × Space → ℝ}
    (c : ContDiff ℝ 1 k) (s : HasCompactSupport k) :
    Good C (fun u p _ => Kernel.Local.hazard cap k (feed P u i) p) := by
  obtain ⟨B,b,u,l⟩ := compact_bound c s
  have h : BoundedPair k B := ⟨c.continuous.measurable,u⟩
  let M := cap.real univ * P.A
  have m : 0 ≤ M := mul_nonneg measureReal_nonneg P.hA
  have t (u : Cell) := (feed_weight P u i).finite
  refine ⟨B+B*M,by positivity,?_,?_⟩
  · intro u x _ _
    rw [← Real.norm_eq_abs]
    exact (h.hazard_bound (t u) x).trans
      ((mul_le_mul_of_nonneg_left (feed_mass P u i) b).trans (le_add_of_nonneg_left b))
  intro u v x y z w _ _
  rw [← Real.norm_eq_abs]
  have d : ‖Kernel.Local.hazard cap k (feed P v i) x - Kernel.Local.hazard cap k (feed P v i) y‖ ≤
      B * ‖x-y‖ * M := by
    rw [Kernel.Local.hazard,Kernel.Local.hazard,← integral_sub (h.slice (t v) x) (h.slice (t v) y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (feed_mass P v i) (by positivity :
      0 ≤ B * ‖x-y‖))
    rw [normOne,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((t v).norm.const_mul _)
    filter_upwards with a
    rw [← sub_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [Prod.norm_def] using l (x,a) (y,a)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Kernel.Local.hazard cap k (feed P v i) x) _).trans ?_
  apply (add_le_add ((h.hazard_lipschitz (t u) (t v) x).trans
    (mul_le_mul_of_nonneg_left (feed_one P u v i) b)) d).trans
  rw [add_mul, mul_right_comm B ‖x-y‖ M]
  exact add_le_add (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (norm_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))) b)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
    (norm_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))) (by positivity))

end Good

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
