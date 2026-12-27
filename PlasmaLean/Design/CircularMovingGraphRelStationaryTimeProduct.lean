/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryTime

/-! # Continuity of the physical birth kernels under moving tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Zone

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- Every instantaneous birth measure is supported in the common ball.
Outside the accepted events the weight in this pushforward vanishes. -/
theorem birth_support {out : Draw → Space} (mo : Measurable out)
    (b : ∀ y, kernel c a.θ y.1 ≠ 0 → ‖out y‖ < momentumCap) (t : ℝ) :
    ∀ᵐ p ∂emits a.ht c (0.01*N) z.u z.v out t, ‖p‖ < momentumCap := by
  rw [emits,Emitter.cloud,ae_map_iff (p := fun x : Space => ‖x‖ < momentumCap)
    mo.aemeasurable
    (measurableSet_lt measurable_id.norm measurable_const),
    ae_withDensity_iff ((event_source z.d mo).meas t).ennreal_ofReal]
  exact ae_of_all _ fun y h => b y (fun k => h (by simp [birthWeight,events,k]))

/-- The instantaneous physical birth measure tests exactly the unmodified
boosted product momentum, with no cutoff on the continuous test. -/
theorem birth_eq {out : Draw → Space} (mo : Measurable out)
    (b : ∀ y, kernel c a.θ y.1 ≠ 0 → ‖out y‖ < momentumCap) {t : ℝ}
    (h : t ∈ Icc (0:ℝ) 10) {f : Space → ℝ} (cf : Continuous f) :
    (∫ p, f p ∂emits a.ht c (0.01*N) z.u z.v out t) = z.birthTest out f t := by
  obtain ⟨C,w⟩ := (isCompact_closedBall (0:Space) momentumCap).exists_bound_of_continuousOn
    cf.continuousOn
  have pos : 0 ≤ C := (norm_nonneg _).trans (w 0 (by simp [momentumCap]))
  exact emission z.d mo cf.measurable pos
    (fun y nz => w _ (mem_closedBall_zero_iff.mpr (b y nz).le)) (fun _ _ => rfl) h

/-- Weak continuity of each instantaneous production measure extends to moving
tests, even when the born momentum distribution is singular. -/
theorem moving_birth {out : Draw → Space} (mo : Measurable out)
    (b : ∀ y, kernel c a.θ y.1 ≠ 0 → ‖out y‖ < momentumCap)
    {r : ℝ} {Y : ℝ → Measure Space}
    (e : Emitter.Weak r (emits a.ht c (0.01*N) z.u z.v out) Y) :
    Moving (z.birthTest out) := by
  have w : Moving (fun f t => ∫ p, f p ∂emits a.ht c (0.01*N) z.u z.v out t) := by
    refine moving_measure (fun t _ => e.1 t) (fun t _ => z.birth_support mo b t) ?_
    intro f cf
    obtain ⟨F,C,mF,bF,eF⟩ := bounded_extension cf
    refine (e.2.2 F mF ⟨C,bF⟩).1.continuousOn.congr ?_
    intro t _
    exact integral_congr_ae ((z.birth_support mo b t).mono fun _ hp => (eF _ hp).symm)
  intro F cf
  exact (w F cf).congr fun t h => (z.birth_eq mo b h (test_slice cf t)).symm

/-- Active alpha births lie inside the common momentum ball. -/
theorem alpha_bound (y : Draw) (nz : kernel c a.θ y.1 ≠ 0) :
    ‖Function.uncurry (outAlpha a.θ) y‖ < momentumCap := by
  have pt : 0 < a.θ := by linarith only [a.ht.1]
  have cap : Collision.A + 6100 < momentumCap := by
    unfold momentumCap
    linarith only [Collision.masses.2.2.2.1.2]
  refine lt_of_le_of_lt ((shell_bounds Collision.positive.2.2.1 _).1.trans
    (add_le_add_right ?_ _)) cap
  exact (alphaU_bounds pt nz (v := y.2) (by simp)).1.2.le

/-- Active neutron births lie inside the same ball. -/
theorem neutron_bound (y : Draw) (nz : kernel c a.θ y.1 ≠ 0) :
    ‖Function.uncurry (outNeutron a.θ) y‖ < momentumCap := by
  have pt : 0 < a.θ := by linarith only [a.ht.1]
  have cap : Collision.N + 16290 < momentumCap := by
    unfold momentumCap
    linarith only [Collision.masses.2.2.2.2.2]
  refine lt_of_le_of_lt ((shell_bounds Collision.positive.2.2.2 _).1.trans
    (add_le_add_right ?_ _)) cap
  obtain ⟨i,act,h,_,_⟩ := alpha_birth pt nz
  have eq : Collision.labFrame (momenta a.θ y.1) = i.frame := by
    rw [h]
    exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  change neutronEnergy a.θ y.1 y.2 ≤ 16290
  rw [neutronEnergy,eq]
  exact (i.neutron_window act («ω» := y.2) (by simp)).2.le

/-- Fast product source against moving tests. -/
theorem moving_fast : Moving z.fastSource := by
  have b := z.moving_birth (outAlpha_measurable a.θ) (alpha_bound (c := c) (a := a))
    (populations z.d).1
  exact fun F cf => (b F cf).sub (continuousOn_const.mul (z.fast_equation.moving F cf))

/-- Neutron production against moving tests. -/
theorem moving_neutral : Moving z.neutralSource :=
  z.moving_birth (outNeutron_measurable a.θ) (neutron_bound (c := c) (a := a))
    (populations z.d).2

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
