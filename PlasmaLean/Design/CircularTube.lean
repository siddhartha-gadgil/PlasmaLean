/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularVelocity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A uniform tube for the angular field-line equation around the seed axis -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Axis
open Harmonic PolynomialField Vacuum Design.RationalStellarator Real Set

/-- The zero offset is a stationary solution in the angular chart. -/
theorem velocity_zero {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    velocity p t 0 0 = 0 := by
  have hz : position t 0 0 = circle t := by simp [position]
  have hr : radial t ((2-cos t) • tangent t) = 0 := by
    simp [radial, tangent, coordVec]; ring
  simp only [velocity, hz, axis_field hp, hr, mul_zero, zero_div]
  simp [tangent, coordVec]

private abbrev W := ℝ × ℝ × ℝ
private def chart (w : W) := position w.1 w.2.1 w.2.2
private def denom (p : Poly) (w : W) := angular w.1 (target p (chart w))

private theorem chart_smooth : ContDiff ℝ 1 chart := by
  unfold chart position circle
  fun_prop

private theorem smooth_pullback {p : Poly} (hh : IsHarmonic p) {w : W}
    (hw : chart w ∈ domain) :
    ContDiffAt ℝ 1 (fun v => target p (chart v)) w := by
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hw)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
    w chart_smooth.contDiffAt

private theorem smooth_component {p : Poly} (hh : IsHarmonic p) {w : W}
    (hw : chart w ∈ domain) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun v => target p (chart v) i) w :=
  (contDiffAt_piLp 2).mp (smooth_pullback hh hw) i

private theorem smooth_denom {p : Poly} (hh : IsHarmonic p) {w : W}
    (hw : chart w ∈ domain) : ContDiffAt ℝ 1 (denom p) w := by
  have h := smooth_component hh hw
  unfold denom angular
  exact ((show ContDiffAt ℝ 1 (fun v : W => -sin v.1) w by fun_prop).mul (h 0)).add
    ((show ContDiffAt ℝ 1 (fun v : W => cos v.1) w by fun_prop).mul (h 1))

private theorem smooth_velocity {p : Poly} (hh : IsHarmonic p) {w : W}
    (hw : chart w ∈ domain) (hd : 1/2 < denom p w) :
    ContDiffAt ℝ 1 (fun v : W => velocity p v.1 v.2.1 v.2.2) w := by
  have h := smooth_component hh hw
  have hn : denom p w ≠ 0 := by linarith
  have he := smooth_denom hh hw
  have hr := ((show ContDiffAt ℝ 1 (fun v : W => cos v.1) w by fun_prop).mul (h 0)).add
    ((show ContDiffAt ℝ 1 (fun v : W => sin v.1) w by fun_prop).mul (h 1))
  have hx : ContDiffAt ℝ 1 (fun v : W => 1+v.2.1) w := by fun_prop
  exact ((hx.mul hr).div he hn).prodMk ((hx.mul (h 2)).div he hn)

/-- On any compact angular window, a single positive transverse radius
keeps the seed in the vacuum domain, controls the angular denominator
and gives a common Lipschitz constant for the transverse velocity. -/
theorem velocity_tube {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (T : ℝ) :
    ∃ (r : ℝ) (K : NNReal), 0 < r ∧ ∀ t ∈ Icc (-T) T,
      LipschitzOnWith K (fun z : ℝ × ℝ => velocity p t z.1 z.2) (Metric.closedBall 0 r) ∧
      ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) r, 0 < 1+z.1 ∧
      1/2 < angular t (target p (position t z.1 z.2)) ∧
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => velocity p w.1 w.2.1 w.2.2) (t,z) := by
  let S : Set W := {w | 0 < 1 + w.2.1 ∧ chart w ∈ domain ∧ 1/2 < denom p w}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have h₁ : ContinuousAt (fun v : W => 1+v.2.1) w := by fun_prop
    have hv : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
    exact Filter.inter_mem (h₁.eventually (lt_mem_nhds hw.1)) (Filter.inter_mem
      (chart_smooth.continuous.continuousAt (hv.isOpen.mem_nhds hw.2.1))
      ((smooth_denom hh hw.2.1).continuousAt.eventually (lt_mem_nhds hw.2.2)))
  have hsub : Icc (-T) T ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ S := by
    rintro ⟨t,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    subst z
    have he : chart (t,0) = circle t := by simp [chart, position]
    refine ⟨by simp, he.symm ▸ circle_mem t, ?_⟩
    have hd : denom p (t,0) = 2-cos t := by
      rw [denom, he, axis_field hp]
      simp [angular, tangent, coordVec]
      linear_combination (2-cos t) * sin_sq_add_cos_sq t
    linarith [cos_le_one t]
  obtain ⟨U, V, _, ho, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hV (mem_singleton _)))
  have hc : Icc (-T) T ×ˢ Metric.closedBall (0 : ℝ × ℝ) r ⊆ S :=
    fun w hw => hUV ⟨hU hw.1, hball hw.2⟩
  have hv : ContDiffOn ℝ 1 (fun w : W => velocity p w.1 w.2.1 w.2.2)
      (Icc (-T) T ×ˢ Metric.closedBall (0 : ℝ × ℝ) r) :=
    fun _ hw => (smooth_velocity hh (hc hw).2.1 (hc hw).2.2).contDiffWithinAt
  obtain ⟨K, hK⟩ := hv.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨r,K,hr,?_⟩
  intro t ht
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have e := hK.dist_le_mul (x := (t,x)) (y := (t,y)) ⟨ht,hx⟩ ⟨ht,hy⟩
    rw [Prod.dist_eq (x := (t,x)), dist_self, max_eq_right dist_nonneg] at e
    exact e
  · intro z hz
    have hw := hc (a := (t,z)) ⟨ht,hz⟩
    exact ⟨hw.1,hw.2.2, smooth_velocity hh hw.2.1 hw.2.2⟩

end PlasmaLean.Circular.Axis
