/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelThermalKinetic

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

def shellK (m : ℝ) (p : Space) := √(m^2+‖p‖^2)-m

variable {m cap : ℝ}

theorem shellK_smooth (hm : 0 < m) : ContDiff ℝ ∞ (shellK m) :=
  ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    (fun x => show m^2+‖x‖^2 ≠ 0 by positivity)).sub contDiff_const

theorem shellK_nonneg (m : ℝ) (x : Space) : 0 ≤ shellK m x :=
  sub_nonneg.mpr (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))

theorem shellK_hit (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) : ∃ x, shellK m x = r := by
  let R := √(r*(2*m+r))
  refine ⟨!₂[R,0,0],?_⟩
  unfold shellK
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change √(m^2+(R^2+(0:ℝ)^2+0^2))-m = r
  rw [show R^2 = _ from sq_sqrt (by positivity : 0 ≤ r*(2*m+r)),
    show m^2+(r*(2*m+r)+(0:ℝ)^2+0^2) = (m+r)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- A nonnegative smooth density supported in a bounded kinetic-energy window. -/
structure WindowDensity (m cap : ℝ) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  nonneg : ∀ x, 0 ≤ f x
  cutoff : ∀ x, cap ≤ shellK m x → f x = 0

namespace WindowDensity
variable {f g : Space → ℝ}

theorem compact (a : WindowDensity m cap f) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (m+cap))
  intro x hx
  rw [mem_closedBall_zero_iff,not_le] at hx
  apply a.cutoff
  have h : ‖x‖ ≤ √(m^2+‖x‖^2) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  unfold shellK
  linarith

theorem integrable (a : WindowDensity m cap f) : Integrable f :=
  a.smooth.continuous.integrable_of_hasCompactSupport a.compact

theorem product (a : WindowDensity m cap f) {h : Space → ℝ} (c : Continuous h) :
    Integrable (fun x => f x*h x) :=
  (a.smooth.continuous.mul c).integrable_of_hasCompactSupport a.compact.mul_right

theorem add (a : WindowDensity m cap f) (b : WindowDensity m cap g) :
    WindowDensity m cap (fun x => f x + g x) :=
  ⟨a.smooth.add b.smooth,fun x y h => by rw [a.radial x y h,b.radial x y h],
    fun x => add_nonneg (a.nonneg _) (b.nonneg _),
    fun x h => by rw [a.cutoff x h,b.cutoff x h,add_zero]⟩

theorem scale (a : WindowDensity m cap f) {r : ℝ} (p : 0 ≤ r) :
    WindowDensity m cap (fun x => r*f x) :=
  ⟨contDiff_const.mul a.smooth,fun x y h => by rw [a.radial x y h],
    fun x => mul_nonneg p (a.nonneg _),fun x h => by rw [a.cutoff x h,mul_zero]⟩

theorem positive (hm : 0 < m) {r : ℝ} (hr : r ∈ Ico 0 cap) {F : ℝ → ℝ}
    (c : ContinuousAt F r) (pos : 0 < F r) (cf : Continuous (F ∘ shellK m)) :
    ∃ f, WindowDensity m cap f ∧ 0 < (∫ x, f x) ∧
      0 < ∫ x, f x * F (shellK m x) := by
  obtain ⟨δ,p,s⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (gt_mem_nhds hr.2) (c (lt_mem_nhds pos)))
  let b : ContDiffBump r := ⟨δ/2,δ,by linarith,by linarith⟩
  let f := ⇑b ∘ shellK m
  have near (x) (h : f x ≠ 0) : shellK m x < cap ∧ 0 < F (shellK m x) :=
    s (show shellK m x ∈ ball r δ from lt_of_not_ge fun j => h (b.zero_of_le_dist j))
  have a : WindowDensity m cap f := by
    refine ⟨b.contDiff.comp (shellK_smooth hm),?_,fun _ => b.nonneg,?_⟩
    · intro x y h; simp [f,shellK,h]
    intro x h
    exact by_contra fun j => (near x j).1.not_ge h
  obtain ⟨x,hx⟩ := shellK_hit hm hr.1
  have eq : f x = 1 := by
    unfold f
    rw [Function.comp_apply,hx]
    exact b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  refine ⟨f,a,integral_pos_of_integrable_nonneg_ne_zero a.smooth.continuous
    a.integrable a.nonneg (x := x) (by rw [eq]; norm_num),?_⟩
  apply integral_pos_of_integrable_nonneg_ne_zero (a.smooth.continuous.mul cf)
    (a.product cf) _ (x := x)
  · change f x * F (shellK m x) ≠ 0
    rw [eq,hx,one_mul]; exact pos.ne'
  intro y
  change 0 ≤ f y * F (shellK m y)
  by_cases h : f y = 0
  · simp [h]
  exact mul_nonneg (a.nonneg _) (near y h).2.le
end WindowDensity

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
