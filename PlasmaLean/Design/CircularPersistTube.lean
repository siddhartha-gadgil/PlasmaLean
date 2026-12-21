/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAngleConstruction

/-! # Uniform control in shrinking tubes along a compact time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {ι : Type*} {l : Filter ι} {T : ℝ}

theorem tube {S : Set ℝ} (cp : IsCompact S) {P : ι → ℝ → Plane → Prop}
    (ev : ∀ t ∈ S, ∀ᶠ z in l ×ˢ (𝓝[S] t ×ˢ 𝓝 (0:Plane)), P z.1 z.2.1 z.2.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ t ∈ S, ∀ x ∈ closedBall (0:Plane) r, P i t x := by
  apply cp.induction_on (p := fun U => ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l,
    ∀ t ∈ U, ∀ x ∈ closedBall (0:Plane) r, P i t x)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro A B sub ⟨r,pr,h⟩
    exact ⟨r,pr,h.mono fun _ ok t ht => ok t (sub ht)⟩
  · rintro A B ⟨r,pr,h⟩ ⟨s,ps,k⟩
    refine ⟨min r s,lt_min pr ps,?_⟩
    filter_upwards [h,k] with i h k t ht x hx
    rcases ht with ht|ht
    · exact h t ht x (closedBall_subset_closedBall (min_le_left _ _) hx)
    · exact k t ht x (closedBall_subset_closedBall (min_le_right _ _) hx)
  · intro t ht
    obtain ⟨a,ha,b,hb,ab⟩ := eventually_prod_iff.mp (ev t ht)
    obtain ⟨c,hc,d,hd,cd⟩ := eventually_prod_iff.mp hb
    obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
    exact ⟨{s | c s},hc,r,pr,ha.mono fun _ hi _ hs _ hx => ab hi (cd hs (sub hx))⟩

structure NearZero (F : ι → ℝ → Plane → Plane) (l : Filter ι) (T : ℝ)
    (A : ℝ → Plane →L[ℝ] Plane) : Prop where
  cont : ContinuousOn A (Icc (-T) T)
  close : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l,
    ∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:Plane) r,
      ContDiffAt ℝ 1 (Function.uncurry (F i)) (t,x) ∧ ‖F i t x‖ < ε ∧
      dist (A t) (fderiv ℝ (F i t) x) < ε

variable {F : ι → ℝ → Plane → Plane} {A : ℝ → Plane →L[ℝ] Plane}

def LocalBounds (F : ℝ → Plane → Plane) (T r K : ℝ) :=
  (∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:Plane) r,
    ContDiffAt ℝ 1 (Function.uncurry F) (t,x) ∧ ‖F t x‖ ≤ 1) ∧
  ∀ t ∈ Icc (-T) T, ∀ u ∈ closedBall (0:Plane) r, ∀ v ∈ closedBall (0:Plane) r,
    ‖F t u - F t v‖ ≤ K*‖u-v‖

theorem NearZero.bounds (h : NearZero F l T A) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ i in l, LocalBounds (F i) T r K := by
  obtain ⟨M,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  obtain ⟨r,pr,ok⟩ := h.close 1 one_pos
  refine ⟨r,|M|+1,pr,by positivity,?_⟩
  filter_upwards [ok] with i good
  refine ⟨fun t ht x hx => ⟨(good t ht x hx).1,(good t ht x hx).2.1.le⟩,?_⟩
  intro t ht u hu v hv
  apply (convex_closedBall (0:Plane) r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) _ _ hv hu
  · intro x hx
    exact ((good t ht x hx).1.differentiableAt one_ne_zero).comp x
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  · intro x hx
    have e := (good t ht x hx).2.2
    rw [dist_comm,dist_eq_norm] at e
    linarith [norm_le_norm_sub_add (fderiv ℝ (F i t) x) (A t),bd t ht,le_abs_self M]

end Persist

end PlasmaLean.Circular.Construction.Flow
