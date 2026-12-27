/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransfer
public import PlasmaLean.Design.CircularMovingGraphRelReactionActivation

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

structure Rate (a : Block) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  val : ℝ → Fiber p → ℝ
  joint : Continuous (fun z : ℝ × Fiber p => val z.1 z.2)
  L : ℝ≥0
  lip : ∀ t, LipschitzWith L (val t)
  max : ℝ≥0
  bound : ∀ t u, val t u ∈ Icc 0 (max : ℝ)
  J : ℝ
  jp : 0 ≤ J
  activated : ∀ t u, val t u * a.count u ≤ J

namespace Block
variable (a : Block)

def raw (u : Fiber p) : Fiber p := a.count u • a.profile p - a.loss u

omit [Fact (1 ≤ p)] in
theorem raw_zero : a.raw (0 : Fiber p) = 0 := by
  have h : a.loss (0 : Fiber p) = 0 := by
    apply Lp.ext
    filter_upwards [a.loss_eq (0 : Fiber p),clip_ae a.M (0 : Fiber p),Lp.coeFn_zero ℝ p μ]
      with y e f g
    simp only [e,take,f,Function.comp_apply,g,Pi.zero_apply,bound_zero,mul_zero]
  have d : a.count (0 : Fiber p) = 0 := by
    rw [count_eq,h]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (Lp.coeFn_zero ..))
  rw [raw,d,h,zero_smul,sub_zero]

theorem raw_lip (hp : p = 1 ∨ p = 2) : ∃ L : ℝ≥0, LipschitzWith L (a.raw (p:=p)) := by
  obtain ⟨C,h⟩ := a.count_lip hp
  have m : LipschitzWith (C*‖a.profile p‖₊) (fun u : Fiber p => a.count u • a.profile p) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,← sub_smul,norm_smul,NNReal.coe_mul,coe_nnNorm,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.dist_le_mul u v) (norm_nonneg _)
  exact ⟨_,m.sub a.loss_lip⟩

omit [Fact (1 ≤ p)] in
theorem count_nonneg (u : Fiber p) : 0 ≤ a.count u := by
  apply integral_nonneg_of_ae
  filter_upwards [clip_box a.mp u] with y h
  exact mul_nonneg (a.mask_range y).1 h.1

theorem raw_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fiber p, ‖a.raw u‖ ≤ C := by
  obtain ⟨L,h,g⟩ := a.loss_size (p:=p)
  refine ⟨μ.real a.window * a.M * ‖a.profile p‖ + L,
    add_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg a.mp) (norm_nonneg _)) h,fun u => ?_⟩
  refine (norm_sub_le ..).trans (add_le_add ?_ (g u))
  rw [norm_smul,Real.norm_of_nonneg (a.count_nonneg u)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [count_eq,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (((a.take_int u).congr (a.loss_eq u).symm).integrableOn)
    (integrableOn_const a.compact.measure_lt_top.ne) ?_
  filter_upwards [ae_restrict_of_ae (a.loss_eq u),ae_restrict_of_ae (clip_box a.mp u)]
    with y e f
  rw [e,take]
  exact (mul_le_of_le_one_left f.1 (a.mask_range y).2).trans f.2

end Block

namespace Rate
variable {a : Block} (r : Rate a p)
def signed (t : ℝ) (u : Fiber p) := r.val t u • a.raw u
def gain (t : ℝ) (u : Fiber p) := (r.max:ℝ) • u + r.signed t u

theorem signed_gain (hp : p = 1 ∨ p = 2) : ∃ K : ℝ≥0,
    Continuous (fun z : ℝ × Fiber p => r.signed z.1 z.2) ∧
    (∀ t, LipschitzWith K (r.signed t)) ∧ ∀ t, r.signed t 0 = 0 := by
  obtain ⟨L,g⟩ := a.raw_lip hp
  obtain ⟨B,b,h⟩ := a.raw_size (p:=p)
  refine ⟨r.max*L+r.L*⟨B,b⟩,r.joint.smul (g.continuous.comp continuous_snd),?_,?_⟩
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    have j := r.bound t u
    have e : r.signed t u - r.signed t v =
        r.val t u • (a.raw u - a.raw v) +
          (r.val t u - r.val t v) • a.raw v := by
      rw [signed,signed,smul_sub,sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg j.1]
    have d := mul_le_mul j.2 (g.norm_sub_le u v) (norm_nonneg _) r.max.coe_nonneg
    refine (add_le_add d (mul_le_mul ((r.lip t).norm_sub_le u v)
      (h v) (norm_nonneg _) (by positivity))).trans_eq ?_
    change (r.max:ℝ) * ((L:ℝ) * ‖u - v‖) + (r.L:ℝ) * ‖u - v‖ * B =
      ((r.max:ℝ)*(L:ℝ) + (r.L:ℝ) * B) * ‖u - v‖
    ring
  · intro t
    rw [signed,Block.raw_zero,smul_zero]

/-- The loss-shifted map has exactly the interface of a Lipschitz fiber lift. -/
theorem regular (hp : p = 1 ∨ p = 2) : ∃ K : ℝ≥0,
    Continuous (fun z : ℝ × Fiber p => r.gain z.1 z.2) ∧
    (∀ t, LipschitzWith K (r.gain t)) ∧ ∀ t, r.gain t 0 = 0 := by
  obtain ⟨L,g,h,e⟩ := r.signed_gain hp
  have d : LipschitzWith ‖(r.max:ℝ)‖₊ (fun u : Fiber p => (r.max:ℝ) • u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
    exact le_rfl
  refine ⟨_,((continuous_const (y := (r.max:ℝ))).smul continuous_snd).add g,fun t => d.add (h t),?_⟩
  intro t
  rw [gain,smul_zero,e,zero_add]
