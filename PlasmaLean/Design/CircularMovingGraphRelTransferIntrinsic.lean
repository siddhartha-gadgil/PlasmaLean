/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferProfile
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal



namespace Window
variable (w : Window) {m cap : ℝ} (h : Profile m cap) (i j : Fin 6)

/-- A reset creates momentum only in the target profile, no matter
how large a window is used to measure and debit the incoming population. -/
theorem intrinsic {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : Rate (w.reset h i j) p)
    (t : ℝ) {R : ℝ} (l : m + cap ≤ R) (u : Fiber p)
    (off : ∀ᵐ y ∂μ, y.2 ∉ closedBall 0 R → u y = 0) :
    ∀ᵐ y ∂μ, y.2 ∉ closedBall 0 R → r.gain t u y = 0 := by
  filter_upwards [r.gain_ae t u,clip_ae w.M u,off] with y e c g b
  have z : h.density y.2 = 0 := by
    apply h.window.cutoff
    rw [mem_closedBall_zero_iff,not_le] at b
    have v : ‖y.2‖ ≤ √(m^2+‖y.2‖^2) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    change cap ≤ √(m^2+‖y.2‖^2) - m
    linarith
  rw [e,g b]
  have d : (w.reset h i j).birth y = 0 := by change place j h.density y = 0; simp [place,z]
  simp only [d,Block.take,show (w.reset h i j).M = w.M from rfl,c,
    Function.comp_apply,g b,bound_zero,mul_zero,sub_zero,add_zero]

def fixed (r : Rate (w.reset h i j) 1) (q : Fin 6 → ℝ)
    (same : q i = q j) (hi : i ∉ fuels) (hj : j ∉ fuels) :
    SourceTerm q r.max (r.J * ceiling h) (m + cap) r.gain where
  K := (r.term q same hi hj).K
  joint := (r.term q same hi hj).joint
  lip := (r.term q same hi hj).lip
  zero := (r.term q same hi hj).zero
  shift := r.max.coe_nonneg
  growth := (r.term q same hi hj).growth
  box := (r.term q same hi hj).box
  fuel := (r.term q same hi hj).fuel
  charged := (r.term q same hi hj).charged
  reach := fun t _ hR => w.intrinsic h i j r t hR

variable (b : Calibrated) (q : ℝ)

def triple (v : Window) (r : Rate (w.alpha b) 1) (l : Rate (v.cold b) 1)
    (k : Rate (v.hot b) 1) :=
  (w.fixed b.ash 4 3 r (charges q) rfl (by simp [fuels]) (by simp [fuels])).add
    ((v.fixed b.low 2 2 l (charges q) rfl (by simp [fuels]) (by simp [fuels])).add
      (v.fixed b.high 2 2 k (charges q) rfl (by simp [fuels]) (by simp [fuels])))

open Kernel.Local.Reaction (Activation)

/-- The fast-transfer coefficient is three times the common activation.
The only local mass hypothesis is the activated fast count bound. -/
def three {p : ℝ≥0∞} [Fact (1 ≤ p)] (θ : Activation p)
    {J : ℝ} (jp : 0 ≤ J) (cap : ∀ t u, θ.value t u * w.number 4 u ≤ J) :
    Rate (w.alpha b) p where
  val t u := 3 * θ.value t u
  joint := θ.joint.const_mul _
  L := 3 * θ.L
  lip t := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      NNReal.coe_mul,mul_assoc]
    norm_num
    simpa only [Real.dist_eq] using (θ.lip t).dist_le_mul u v
  max := 3
  bound t u := by
    have h := θ.bound t u
    norm_num [mem_Icc]
    constructor <;> linarith [h.1,h.2]
  J := 3 * J
  jp := by positivity
  activated t u := by
    rw [alpha,reset_count,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap t u) (by norm_num)
