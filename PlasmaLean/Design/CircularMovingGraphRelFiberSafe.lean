/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelFiberLocal
public import PlasmaLean.Design.CircularMovingGraphRelMildGauss
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesMomentumHistory

/-! # Momentum fibers of the six-species phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {G : ℝ → Fiber p → Fiber p} {K : ℝ≥0}
    (c : Continuous (fun z : ℝ × Fiber p => G z.1 z.2))
    (l : ∀ t, LipschitzWith K (G t)) (z : ∀ t, G t 0 = 0)
    {M N T ρ P : ℝ}

theorem curry_box {u : Global p} (e : Box M u) :
    ∀ᵐ x : Space, Box M (curry hp u x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod e,curry_ae hp u] with x a b
  filter_upwards [a,b] with y r s
  rw [s]
  exact r

theorem lift_safe (s : Safe G K T ρ M N) : Safe (lift hp c l z) K T ρ M N := by
  refine ⟨s.start,s.growth,s.loss,(lift_gain hp c l z T).joint.continuousOn,
    fun t _ => (lift_lip hp c l z t).lipschitzOnWith,?_⟩
  intro t ht u a
  unfold Box
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact measurableSet_Icc.preimage (Lp.stronglyMeasurable _).measurable
  filter_upwards [curry_box hp a,lift_ae hp c l z t u] with x r g
  filter_upwards [s.gain t ht _ r,g] with y i j
  rw [← j]
  exact i

variable {A : ℝ → Fiber 1 → Fiber 1}
    (ca : Continuous (fun x : ℝ × Fiber 1 => A x.1 x.2))
    (la : ∀ t, LipschitzWith K (A t)) (za : ∀ t, A t 0 = 0)

theorem lift_local (T : ℝ) : Local (lift (by simp) ca la za) T :=
  fun t _ _ _ u => lift_support (by simp) ca la za t u Metric.isClosed_closedBall.measurableSet

theorem lift_conserves (q : Fin 6 → ℝ)
    (h : ∀ t ∈ Icc 0 T, ∀ u, Box (M+t*N) u →
      (∫ y, A t u y * q y.1 ∂Species.μ) = ρ * ∫ y, u y * q y.1 ∂Species.μ) :
    Burn.Rel.Mild.Conserves q T ρ M N (lift (by simp) ca la za) := by
  intro t ht u b
  filter_upwards [curry_box (by simp) b,curry_ae (by simp) u,lift_ae (by simp) ca la za t u]
    with x r e g
  unfold Species.density
  exact (integral_congr_ae (g.symm.mul (EventuallyEq.rfl (f := fun y => q y.1)))).trans
    ((h t ht _ r).trans (congrArg (ρ * ·) (integral_congr_ae (e.mul EventuallyEq.rfl))))

theorem lift_momentum (h : ∀ t ∈ Icc 0 T, ∀ r ≥ P, ∀ u : Fiber 1,
    (∀ᵐ y ∂Species.μ, y.2 ∉ Metric.closedBall 0 r → u y = 0) →
    ∀ᵐ y ∂Species.μ, y.2 ∉ Metric.closedBall 0 r → A t u y = 0) :
    MomentumLocal P T (lift (by simp) ca la za) := by
  intro t ht r hr u a
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · simp only [imp_iff_not_or,not_not]
    exact (Metric.isClosed_closedBall.measurableSet.preimage
      (measurable_snd.comp measurable_snd)).union
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
  filter_upwards [Measure.ae_ae_of_ae_prod a,curry_ae (by simp) u,lift_ae (by simp) ca la za t u]
    with x b e g
  have d : ∀ᵐ y ∂Species.μ, y.2 ∉ Metric.closedBall 0 r → curry (by simp) u x y = 0 := by
    filter_upwards [b,e] with y i j k
    exact j.trans (i k)
  filter_upwards [h t ht r hr _ d,g] with y i j k
  exact j.symm.trans (i k)

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
