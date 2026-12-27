/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarWindow

/-! # Scalar work balances on the full spacetime strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {T σ : ℝ} {I : ℝ → ℝ} {J : ℝ × ℝ → ℝ} {φ a b : ℝ → ℝ → ℝ}

/-- The test integrand and the corresponding initial slice are genuinely integrable. -/
structure Balance (T : ℝ) (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  spaceTime : Integrable f (slab T)
  initial : Integrable g
  eq : (∫ z, f z ∂slab T) = ∫ x, g x

namespace Balance
variable {f h : ℝ × ℝ → ℝ} {g l : ℝ → ℝ}

theorem add (u : Balance T f g) (v : Balance T h l) :
    Balance T (fun z => f z + h z) (fun x => g x + l x) := by
  refine ⟨u.spaceTime.add v.spaceTime,u.initial.add v.initial,?_⟩
  rw [integral_add u.spaceTime v.spaceTime,integral_add u.initial v.initial,u.eq,v.eq]

theorem mul (u : Balance T f g) (c : ℝ) :
    Balance T (fun z => c*f z) (fun x => c*g x) := by
  refine ⟨u.spaceTime.const_mul c,u.initial.const_mul c,?_⟩
  rw [integral_const_mul,integral_const_mul,u.eq]

theorem replace (u : Balance T f g) (r : ∀ z, f z = h z) (s : ∀ x, g x = l x) :
    Balance T h l := by rw [← funext r,← funext s]; exact u
end Balance

def modeWork (σ : ℝ) (I : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (φ a b : ℝ → ℝ → ℝ)
    (z : ℝ × ℝ) :=
  -(mode σ I J z ^ 2 * (a z.1 z.2 + σ*b z.1 z.2)) +
    2 * mode σ I J z * J z * φ z.1 z.2

theorem modeWork_integrable (σ : ℝ) (i : Bounded I) (j : Bounded J)
    (h : Partials φ a b) (k : Window T φ) :
    Integrable (modeWork σ I J φ a b) (slab T) := by
  obtain ⟨C,pc,c⟩ := mode_bound σ i j T
  obtain ⟨D,_,d⟩ := j.positive
  have m := mode_meas σ i.1 j.1
  obtain ⟨u,v⟩ := h.integrable k
  have x := (u.add (v.const_mul σ)).bdd_mul (m.pow_const 2).aestronglyMeasurable
    (c:=C^2) (by
      filter_upwards [slab_interior T] with z l
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (c _ (Ioo_subset_Icc_self l) _) _)
  have y := (k.integrable h.cont).bdd_mul
    (((measurable_const (a:=(2:ℝ))).mul m).mul j.1).aestronglyMeasurable
    (c:=‖(2:ℝ)‖ * C * D) (by
      filter_upwards [slab_interior T] with z l
      simp only [Pi.mul_apply,norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (c _ (Ioo_subset_Icc_self l) _)
        (norm_nonneg _)) (d _) (norm_nonneg _) (by positivity))
  exact x.neg.add y

/-- Integrate the scalar Maxwell energy along the rays on which the
quadratic chain rule is valid. No derivative of the incident step occurs. -/
theorem mode_balance (σ : ℝ) (p : 0 ≤ T) (i : Bounded I) (j : Bounded J)
    (h : Partials φ a b) (k : Window T φ) (e : ∀ x, φ T x = 0) :
    Balance T (modeWork σ I J φ a b) (fun x => I x ^ 2 * φ 0 x) := by
  have r := modeWork_integrable σ i j h k
  obtain ⟨C,d⟩ := i.2
  refine ⟨r,(k.initial p h.cont).bdd_mul (i.1.pow_const 2).aestronglyMeasurable
    (c:=C^2) (by
      filter_upwards with x
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (d x) _),?_⟩
  rw [by_rays r σ]
  apply integral_congr_ae
  filter_upwards with x
  refine Eq.trans ?_ (energy_ray (j.interval σ x T) h e σ x (I x))
  rw [intervalIntegral.integral_of_le p]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t l
  rw [modeWork,mode_on σ x I J l.1.le]

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
