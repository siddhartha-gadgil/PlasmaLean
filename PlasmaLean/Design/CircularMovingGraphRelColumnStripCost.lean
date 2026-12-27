/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripWeight

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T σ η L R M P : ℝ} {U : ℝ → Y → ℝ} {G : ℝ × Space → ℝ} {ρ : Space → ℝ}

def delta (U : ℝ → Y → ℝ) (G : ℝ × Space → ℝ) (x : Front.Phase) :=
  |U x.1.1 (x.1.2,x.2) - G (x.1.1,x.2)|

def cost (η : ℝ) (U : ℝ → Y → ℝ) (z : Pair) :=
  |increment η (U z.1) z.2| + 1 + 1/‖z.2.1.2‖

def base (P η : ℝ) (ρ : Space → ℝ) (U : ℝ → Y → ℝ) (z : Pair) :=
  if ‖z.2.1.2‖ < P then beta z.2.1.1 * ρ z.2.1.2 / η * cost η U z * kernel η z else 0

def term (σ P η : ℝ) (ρ : Space → ℝ) (U : ℝ → Y → ℝ) (z : Pair) :=
  flag σ η (left z).1 * base P η ρ U z

theorem base_pos (p : 0 < η) (v : ∀ x, 0 ≤ ρ x) (z : Pair) : 0 ≤ base P η ρ U z := by
  have := beta_pos z.2.1.1
  have := v z.2.1.2
  have u : 0 ≤ kernel η z := J_pos _ _
  unfold base cost
  split <;> positivity

theorem base_meas (P η : ℝ) (u : Measurable (Function.uncurry U)) (v : Measurable ρ) :
    Measurable (base P η ρ U) := by
  have h : Measurable (kernel η) := (J_meas η).comp (by fun_prop : Measurable (fun z : Pair => z.2.2-z.2.1))
  have b := beta_smooth.continuous.measurable
  have m : Measurable (fun z : Pair => U z.1 z.2.1) :=
    u.comp (by fun_prop : Measurable (fun z : Pair => (z.1,z.2.1)))
  have n : Measurable (fun z : Pair => U z.1 z.2.2) :=
    u.comp (by fun_prop : Measurable (fun z : Pair => (z.1,z.2.2)))
  have a : Measurable (cost η U) := by
    unfold cost increment
    fun_prop
  unfold base
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

def rateFactor := 3 * exp 1

theorem rate_pos : 0 ≤ rateFactor := by unfold rateFactor; positivity

theorem weight_move (d : η ≤ 1) (w : Weight η R L M ρ) {x y : Y} (xy : ‖y-x‖ ≤ η) :
    beta x.1 * ρ x.2 ≤ rateFactor * (beta y.1 * ρ y.2) := by
  have q : |y.1-x.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (y-x)).trans (xy.trans d)
  have a := beta_move x.1 _ q
  rw [add_sub_cancel] at a
  exact (mul_le_mul a (w.move x.2 y.2 ((norm_snd_le (y-x)).trans xy)) (w.pos _)
    (mul_nonneg (exp_pos _).le (beta_pos _).le)).trans_eq (by unfold rateFactor; ring)

def Regular (L : ℝ) (G : ℝ × Space → ℝ) :=
  ∀ t p q, |G (t,q) - G (t,p)| ≤ L * ‖q-p‖

theorem regular (a : ContDiff ℝ 1 G) (k : HasCompactSupport G) :
    ∃ L, 0 ≤ L ∧ Regular L G := by
  obtain ⟨L,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous (a.continuous_fderiv one_ne_zero)
  refine ⟨L,(norm_nonneg _).trans (b 0),fun t p q => ?_⟩
  have j := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => a.differentiable one_ne_zero x) (fun x _ => b x) (mem_univ (t,p)) (mem_univ (t,q))
  simpa [Prod.norm_def,Real.norm_eq_abs] using j

theorem triangle (l : 0 ≤ L) (g : Regular L G) (z : Pair) (h : ‖z.2.2-z.2.1‖ ≤ η) :
    |U z.1 z.2.2 - U z.1 z.2.1| ≤ delta U G (left z) + delta U G (right z) + L*η := by
  have a := (g z.1 z.2.1.2 z.2.2.2).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le (z.2.2-z.2.1)).trans h) l)
  simp only [delta,left,right]
  have h₁ := abs_le.mp (le_refl |U z.1 z.2.2 - G (z.1,z.2.2.2)|)
  have h₂ := abs_le.mp (le_refl |U z.1 z.2.1 - G (z.1,z.2.1.2)|)
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
