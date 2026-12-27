/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphGasLaunchGaussian

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {ψ : ℝ → ℝ} {T : ℝ}

/-- A compact spatial test averaged over all terminal vertices whose
backward cone contains the spacetime point. -/
def triangle (T : ℝ) (ψ : ℝ → ℝ) (s x : ℝ) :=
  ∫ y in (x - (T-s))..(x + (T-s)), ψ y

theorem triangle_nonneg (h : ∀ y, 0 ≤ ψ y) {s : ℝ} (hs : s ≤ T) (x : ℝ) :
    0 ≤ triangle T ψ s x :=
  intervalIntegral.integral_nonneg (by linarith) (fun y _ => h y)

theorem triangle_mass (c : Continuous ψ) (k : HasCompactSupport ψ)
    {s : ℝ} (hs : s ≤ T) :
    (∫ x, triangle T ψ s x) = 2*(T-s)*(∫ y, ψ y) := by
  let r := T-s
  have e (x : ℝ) : triangle T ψ s x = ∫ y in -r..r, ψ (x+y) := by
    rw [intervalIntegral.integral_comp_add_left,triangle,sub_eq_add_neg x]
  have m := c.integrable_of_hasCompactSupport k (μ := volume)
  have i : Integrable (Function.uncurry (fun x y : ℝ => ψ (x+y)))
      (volume.prod (volume.restrict (Ioc (-r) r))) := by
    refine (integrable_prod_iff' (c.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => m.comp_add_right y,?_⟩
    change Integrable (fun y => ∫ x, ‖ψ (x+y)‖) (volume.restrict (Ioc (-r) r))
    have a (y : ℝ) : (∫ x, ‖ψ (x+y)‖) = ∫ x, ‖ψ x‖ :=
      integral_add_right_eq_self (fun x => ‖ψ x‖) y
    simp_rw [a]
    exact integrable_const _
  have p : -r ≤ r := by unfold r; linarith
  simp_rw [e,intervalIntegral.integral_of_le p]
  rw [integral_integral_swap i]
  simp_rw [integral_add_right_eq_self ψ]
  rw [← intervalIntegral.integral_of_le p, intervalIntegral.integral_const,smul_eq_mul]
  unfold r
  ring

theorem triangle_area (c : Continuous ψ) (k : HasCompactSupport ψ) (h : 0 ≤ T) :
    (∫ s in Ioc 0 T, ∫ x, triangle T ψ s x) = T^2 * (∫ x, ψ x) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s => 2*(T-s)*(∫ x, ψ x))
    (fun _ hs => triangle_mass c k hs.2),integral_mul_const,integral_const_mul,
    ← intervalIntegral.integral_of_le h,intervalIntegral.integral_sub (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

theorem triangle_derivs (c : Continuous ψ) (T s x : ℝ) :
    HasDerivAt (fun t => triangle T ψ t x) (-ψ (x+(T-s)) - ψ (x-(T-s))) s ∧
    HasDerivAt (triangle T ψ s) (ψ (x+(T-s)) - ψ (x-(T-s))) x := by
  let H (z : ℝ) := ∫ y in (0:ℝ)..z, ψ y
  have d (z) : HasDerivAt H (ψ z) z := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e (u v : ℝ) : triangle T ψ u v = H (v+(T-u)) - H (v-(T-u)) :=
    (intervalIntegral.integral_interval_sub_left (c.intervalIntegrable 0 _)
      (c.intervalIntegrable 0 _)).symm
  constructor
  · simp_rw [e]
    have a := (hasDerivAt_id' s).const_sub T
    simpa [Function.comp_def,Pi.sub_def] using
      ((d _).comp s (a.const_add x)).sub ((d _).comp s (a.const_sub x))
  · rw [funext (e s)]
    simpa [Function.comp_def,Pi.sub_def] using
      ((d _).comp x ((hasDerivAt_id' x).add_const (T-s))).sub
        ((d _).comp x ((hasDerivAt_id' x).sub_const (T-s)))

theorem triangle_support (k : HasCompactSupport ψ) (T : ℝ) :
    ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x : ℝ, R < |x| → triangle T ψ s x = 0 := by
  obtain ⟨r,h⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp k.isBounded
  refine ⟨r+T,fun s hs x hx => ?_⟩
  rw [triangle,intervalIntegral.integral_of_le (by linarith [hs.2])]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  by_contra nz
  have l := h (subset_tsupport ψ (show y ∈ Function.support ψ from nz))
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at l
  rcases lt_abs.mp hx with t|t <;> linarith [hy.1,hy.2,hs.1]

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
