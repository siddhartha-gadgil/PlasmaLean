/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelFiberLift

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

theorem lift_compatible {A : ℝ → Fiber 1 → Fiber 1} {B : ℝ → Fiber 2 → Fiber 2}
    {K L : ℝ≥0} (ca : Continuous (fun x : ℝ × Fiber 1 => A x.1 x.2))
    (la : ∀ t, LipschitzWith K (A t)) (za : ∀ t, A t 0 = 0)
    (cb : Continuous (fun x : ℝ × Fiber 2 => B x.1 x.2))
    (lb : ∀ t, LipschitzWith L (B t)) (zb : ∀ t, B t 0 = 0)
    (ab : ∀ t (u : Fiber 1) (v : Fiber 2), ⇑u =ᵐ[Species.μ] ⇑v →
      ⇑(A t u) =ᵐ[Species.μ] ⇑(B t v)) :
    RelJump.Compatible (lift (by simp) ca la za) (lift (by simp) cb lb zb) := by
  intro t u v e
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod e,curry_ae (by simp) u,curry_ae (by simp) v,
    lift_ae (by simp) ca la za t u,lift_ae (by simp) cb lb zb t v] with x a d f g j
  exact g.symm.trans ((ab t _ _ (d.trans (EventuallyEq.trans a f.symm))).trans j)

theorem lift_support (t : ℝ) (u : Global p) {s : Set Space} (ms : MeasurableSet s)
    (a : ∀ᵐ y ∂ν, y.1 ∉ s → u y = 0) :
    ∀ᵐ y ∂ν, y.1 ∉ s → lift hp c l z t u y = 0 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · simp only [imp_iff_not_or,not_not]
    exact (ms.preimage measurable_fst).union
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
  filter_upwards [Measure.ae_ae_of_ae_prod a,curry_ae hp u,lift_ae hp c l z t u] with x d r b
  by_cases hx : x ∈ s
  · exact ae_of_all _ fun _ j => (j hx).elim
  have h : curry hp u x = 0 := by
    apply Lp.ext
    filter_upwards [d,r,Lp.coeFn_zero ℝ p Species.μ] with y i j k
    rw [j,i hx,k]; rfl
  rw [h,z] at b
  filter_upwards [b,Lp.coeFn_zero ℝ p Species.μ] with y i j _
  exact i.symm.trans j

section
variable {B : ℝ → Fiber 2 → Fiber 2}
    (cb : Continuous (fun x : ℝ × Fiber 2 => B x.1 x.2))
    (lb : ∀ t, LipschitzWith K (B t)) (zb : ∀ t, B t 0 = 0)

theorem restrict_lift (t : ℝ) (a : Space) (r : ℝ) (u : Global 2) :
    restrictBall a r (lift (by simp) cb lb zb t u) =
      lift (by simp) cb lb zb t (restrictBall a r u) := by
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards [curry_ae (by simp) u,curry_ae (by simp) (restrictBall a r u),
    lift_ae (by simp) cb lb zb t u,lift_ae (by simp) cb lb zb t (restrictBall a r u),
    Measure.ae_ae_of_ae_prod (ball_ae a r u),
    Measure.ae_ae_of_ae_prod (ball_ae a r (lift (by simp) cb lb zb t u))]
    with x d e f g i j
  by_cases hx : x ∈ Metric.ball a r
  · have l : curry (by simp) (restrictBall a r u) x = curry (by simp) u x := by
      apply Lp.ext
      filter_upwards [d,e,i] with y s w b
      rw [w,s]
      simp [cylinder,hx] at b
      exact b
    rw [l] at g
    filter_upwards [f,g,j] with y s w b
    exact (show insideBall a r _ (x,y) = lift (by simp) cb lb zb t u (x,y) by
      simpa [cylinder,hx] using b).trans (s.symm.trans w)
  · have l : curry (by simp) (restrictBall a r u) x = 0 := by
      apply Lp.ext
      filter_upwards [e,i,Lp.coeFn_zero ℝ 2 Species.μ] with y w b s
      rw [w,s]
      simp [cylinder,hx] at b
      exact b
    rw [l,zb] at g
    filter_upwards [g,j,Lp.coeFn_zero ℝ 2 Species.μ] with y w b s
    exact (show insideBall a r _ (x,y) = 0 by
      simpa [cylinder,hx] using b).trans (s.symm.trans w)

theorem local_lip (t : ℝ) (a : Space) (r : ℝ) (u v : Global 2) :
    ‖restrictBall a r (lift (by simp) cb lb zb t u - lift (by simp) cb lb zb t v)‖ ≤
      K * ‖restrictBall a r (u - v)‖ := by
  rw [map_sub,restrict_lift,restrict_lift,map_sub]
  exact (lift_lip (by simp) cb lb zb t).norm_sub_le _ _
end

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
