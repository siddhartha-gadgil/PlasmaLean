/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralWindow

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {ψ : ℝ → ℝ} {T h : ℝ}

def slab (h : ℝ) (ψ : ℝ → ℝ) (u : ℝ) := ∫ y in u..u+h, ψ y

def tent (T h : ℝ) (ψ : ℝ → ℝ) (u : ℝ) :=
  h * tail T ψ u - slab h (tail T ψ) u

theorem slab_diff (c : Continuous ψ) (T h u : ℝ) :
    slab h ψ u = tail T ψ u - tail T ψ (u+h) := by
  rw [eq_sub_iff_add_eq]
  exact intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _)

theorem slab_cont (c : Continuous ψ) (h : ℝ) : Continuous (slab h ψ) := by
  have g : Continuous (tail 0 ψ) :=
    continuous_iff_continuousAt.mpr fun t => (tail_deriv c _ t).continuousAt
  simp_rw [show slab h ψ = fun u => tail 0 ψ u - tail 0 ψ (u+h) from funext (slab_diff c _ _)]
  exact g.sub (g.comp (continuous_id.add continuous_const))

theorem tent_deriv (c : Continuous ψ) (T h u : ℝ) :
    HasDerivAt (tent T h ψ) (slab h ψ u - h * ψ u) u := by
  have g : Continuous (tail T ψ) :=
    continuous_iff_continuousAt.mpr fun t => (tail_deriv c _ t).continuousAt
  have a := tail_deriv g T u
  have b := (tail_deriv g T (u+h)).comp u ((hasDerivAt_id' u).add_const h)
  have r := ((tail_deriv c T u).const_mul h).sub (a.sub b)
  rw [slab_diff c T h u,show tent T h ψ = fun y =>
    h * tail T ψ y - (tail T (tail T ψ) y - tail T (tail T ψ) (y+h)) by
      ext y; rw [tent,slab_diff g T]]
  convert r using 1 <;> first | rfl | ring

theorem slab_nonneg (p : ∀ x, 0 ≤ ψ x) (ph : 0 ≤ h) (u : ℝ) : 0 ≤ slab h ψ u :=
  intervalIntegral.integral_nonneg (le_add_of_nonneg_right ph) fun t _ => p t

theorem slab_le (i : Integrable ψ) (p : ∀ x, 0 ≤ ψ x) (ph : 0 ≤ h) (u : ℝ) :
    slab h ψ u ≤ ∫ t, ψ t := by
  rw [slab,intervalIntegral.integral_of_le (le_add_of_nonneg_right ph)]
  exact setIntegral_le_integral i (ae_of_all _ p)

theorem tent_bounds (c : Continuous ψ) (p : ∀ x, 0 ≤ ψ x) (ph : 0 < h) (T u : ℝ) :
    tent T h ψ u ∈ Icc 0 (h * slab h ψ u) := by
  have m : Antitone (tail T ψ) := by
    intro a b ab
    have r := slab_nonneg p (sub_nonneg.mpr ab) a
    rw [slab_diff c T,add_sub_cancel] at r
    exact sub_nonneg.mp r
  have g : Continuous (tail T ψ) :=
    continuous_iff_continuousAt.mpr fun t => (tail_deriv c _ t).continuousAt
  have j := g.intervalIntegrable u (u+h) (μ:=volume)
  have b := intervalIntegral.integral_mono_on (le_add_of_nonneg_right ph.le) j
    (intervalIntegrable_const (c:=tail T ψ u)) fun _ l => m l.1
  have a := intervalIntegral.integral_mono_on (le_add_of_nonneg_right ph.le)
    (intervalIntegrable_const (c:=tail T ψ (u+h))) j fun _ l => m l.2
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at a b
  unfold tent
  rw [slab_diff c T h u]
  exact ⟨sub_nonneg.mpr b,by unfold slab; linarith⟩

theorem slab_zero (z : ∀ t, T ≤ t → ψ t = 0) (ph : 0 < h) {u : ℝ} (l : T ≤ u) :
    slab h ψ u = 0 := by
  rw [slab,intervalIntegral.integral_of_le (le_add_of_nonneg_right ph.le),
    setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => 0)
      (fun t ht => z t (l.trans ht.1.le))]
  simp

theorem slab_mass (c : Continuous ψ) (k : HasCompactSupport ψ) (ph : 0 < h) :
    (∫ t, slab h ψ t) = h * ∫ t, ψ t := by
  have i := c.integrable_of_hasCompactSupport (μ:=volume) k
  have j : Integrable (Function.uncurry (fun (t u : ℝ) => ψ (t+u)))
      (volume.prod (volume.restrict (Ioc 0 h))) := by
    have l : IsFiniteMeasure (volume.restrict (Ioc 0 h)) := ⟨by simp⟩
    refine (integrable_prod_iff' (by fun_prop)).mpr
      ⟨ae_of_all _ (fun u => i.comp_add_right u),?_⟩
    simp only [Function.uncurry]
    simp_rw [integral_add_right_eq_self (fun t => ‖ψ t‖)]
    exact integrable_const _
  have r (t) : slab h ψ t = ∫ u in Ioc 0 h, ψ (t+u) := by
    rw [← intervalIntegral.integral_of_le ph.le,intervalIntegral.integral_comp_add_left,add_zero]
    rfl
  simp_rw [r]
  rw [integral_integral_swap j]
  simp_rw [integral_add_right_eq_self ψ]
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left ph.le,smul_eq_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
