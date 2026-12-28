/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapLocalObserve
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit

/-! # Uniform local bounds at a fixed momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse.Discrepancy.Exterior
open CapLocal
variable {k : MaxwellGroup.Kernel} {h : ℝ}

theorem unit_mass (p : k.UnitAt h) : (∫ x, ‖k.f x‖) ≤ 1 := by
  simp_rw [Real.norm_of_nonneg (p.pos _)]
  exact p.mass.le

theorem observe_eq (p : k.UnitAt h) (a : Space) (R : ℝ)
    {J : Space → MaxwellGroup.Fiber} {U : MaxwellGroup.State}
    (e : ∀ᵐ y, y ∈ ball a (R+h) → J y = U y) (x : Space) (hx : x ∈ ball a R) :
    (∫ y, k.f (x-y) • J y) = k.observe U x := by
  apply integral_congr_ae
  filter_upwards [e] with y j
  by_cases b : y ∈ ball a (R+h)
  · rw [j b]
  have d : h < ‖x-y‖ := by
    rw [← dist_eq_norm,dist_comm]
    rw [mem_ball,not_lt] at b
    linarith [dist_triangle y x a,mem_ball.mp hx]
  simp [p.radius _ d.le]

theorem source_local (p : k.UnitAt h) (a : Space) (R : ℝ)
    (J : MaxwellGroup.Current) (b : MemLp (⇑J) 2 (volume.restrict (ball a (R+h)))) :
    ‖localization a R (k.source J)‖^2 ≤ ∫ x in ball a (R+h), ‖J x‖^2 := by
  have m := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr b
  let U := m.toLp _
  have e : ∀ᵐ y, y ∈ ball a (R+h) → J y = U y := by
    filter_upwards [m.coeFn_toLp] with y j hy
    exact ((j.trans (indicator_of_mem hy _))).symm
  rw [local_norm,ballEnergy]
  have u : (∫ x in ball a R, ‖k.source J x‖^2) = ∫ x in ball a R, ‖k.observe U x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (k.source_ae J)]
      with x hx q
    rw [q,observe_eq p a R e x hx]
  rw [u]
  refine (observe_ball k (unit_mass p) U a R).trans_eq ?_
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x j
  change U x = _ at j
  rw [j]
  by_cases hx : x ∈ ball a (R+h) <;> simp [hx]

theorem observed_local (p : k.UnitAt h) (U : MaxwellGroup.State) (a : Space) (R : ℝ) :
    (∫ x in ball a R, ‖k.observe U x‖^2) ≤ ‖localization a (R+h) U‖^2 := by
  have e : ∀ᵐ y, y ∈ ball a (R+h) → U y = localize a (R+h) U y := by
    filter_upwards [localized a (R+h) U] with y j hy
    exact ((j.trans (indicator_of_mem hy _))).symm
  have eq (x) (hx : x ∈ ball a R) : k.observe U x = k.observe (localize a (R+h) U) x :=
    observe_eq p a R e x hx
  rw [setIntegral_congr_fun measurableSet_ball (show EqOn (fun x => ‖k.observe U x‖^2)
    (fun x => ‖k.observe (localize a (R+h) U) x‖^2) (ball a R) from
      fun x h => by simp only [eq x h])]
  refine (observe_ball k (unit_mass p) _ _ _).trans ?_
  rw [local_norm,ballEnergy,← integral_indicator measurableSet_ball]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [localized a (R+h) U] with x e
  rw [e]
  by_cases b : x ∈ ball a (R+h) <;> simp [b]
theorem readE_radius {T : ℝ} (p : 0 ≤ T) (u : History T)
    (unit : k.UnitAt h)
    (a : Space) (R t : ℝ) :
    (∫ x in ball a R, ‖(E k p u).val t x‖^2) ≤
      ‖localization a (R+h) (u (projIcc 0 T p t))‖^2 := by
  let U := u (projIcc 0 T p t)
  refine le_trans ?_ (observed_local unit U a R)
  have i : IntegrableOn (fun x => ‖k.observe U x‖^2) (ball a R) := (((k.observe_smooth U).continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i
  exact ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (readE_bound (k.observe U x)) 2
