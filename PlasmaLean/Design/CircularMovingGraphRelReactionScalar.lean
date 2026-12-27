/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionBounds

/-! # Lipschitz estimates on the local one- and two-norm fibers -/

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

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {out : Outcome} (P : Parameters)

/-- Variation of a marginal is controlled by variation of the common event density.
The incident box provides a uniform Lipschitz constant. -/
theorem Outlet.one (o : Outlet out) (u v : Fiber 1) :
    normOne volume (density P out u - density P out v) ≤ (2 * P.loss) * ‖u-v‖ := by
  obtain ⟨m,a,_⟩ := o.regular P u
  obtain ⟨n,b,_⟩ := o.regular P v
  have k : BoundedPair (scaledRate P.c P.q) P.K := scaledRate_bound P.hc P.q
  have r : ∀ x, 0 ≤ scaledRate P.c P.q x :=
    fun x => mul_nonneg P.hq (accepted_range P.hc x).1
  have h : normOne volume (density P out u - density P out v) ≤
      pairError cap cap P.K (feed P u 0) (feed P u 1) (feed P v 0) (feed P v 1) :=
    normOne_test a b (fun _ => k.gain_lipschitz r (feed_population P u 0)
      (feed_population P u 1) (feed_population P v 0) (feed_population P v 1) o.cont)
  have x : normOne cap (feed P u 0 - feed P v 0) * normOne cap (feed P u 1) ≤
      ‖u-v‖ * P.mass :=
    mul_le_mul (feed_one P u v 0) (feed_mass P u 1)
      (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  have y : normOne cap (feed P v 0) * normOne cap (feed P u 1 - feed P v 1) ≤
      P.mass * ‖u-v‖ :=
    mul_le_mul (feed_mass P v 0) (feed_one P u v 1)
      (integral_nonneg fun _ => norm_nonneg _) P.nonneg.2.1
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left x P.nonneg.1)
    (mul_le_mul_of_nonneg_left y P.nonneg.1)).trans_eq ?_)
  rw [Parameters.loss]
  ring

/-- Squared L² variation of the event on the two incoming momentum slots. -/
theorem pair_two (u v : Fiber 2) :
    (∫ z, (pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) z -
      pairDensity (scaledRate P.c P.q) (feed P v 0) (feed P v 1) z)^2 ∂cap.prod cap) ≤
      (4 * P.K^2 * (cap.real univ * P.A^2)) * ‖u-v‖^2 := by
  have h := Weight.pair_square (scaledRate_bound P.hc P.q) (feed_weight P u 0)
    (feed_weight P u 1) (feed_weight P v 0) (feed_weight P v 1)
  have a := mul_le_mul (feed_two P u v 0) (feed_square P u 1)
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have b := mul_le_mul (feed_square P v 0) (feed_two P u v 1)
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg measureReal_nonneg (sq_nonneg _))
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add a b)
    (by positivity)).trans_eq ?_)
  rw [Parameters.K]
  ring

/-- The isotropic direction variable has mass one. The projected square integral
therefore incurs one compression factor in the outgoing coordinate only. -/
theorem Outlet.two (o : Outlet out) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : Fiber 2,
      (∫ x, (density P out u x - density P out v x)^2) ≤ K * ‖u-v‖ ^ 2 := by
  obtain ⟨C,t,b⟩ := o.compression
  have p : 0 ≤ cap.real univ := measureReal_nonneg
  refine ⟨C * (4 * P.K^2 * (cap.real univ * P.A^2)),by positivity,?_⟩
  intro u v
  rw [density,density,law,law,gain_active,gain_active,mul_assoc]
  have k := (event P u).transport_square (event P v) o.cont.measurable t (b P.c)
  refine k.trans (mul_le_mul_of_nonneg_left ?_ t.le)
  have i (w : Fiber 2) := (feed_weight P w 0).event (feed_weight P w 1) P.hc P.hq
  refine (setIntegral_le_integral ((i u).diff_sq (i v)) (ae_of_all _ fun _ =>
    sq_nonneg _)).trans ?_
  have h := integral_fun_fst (μ := cap.prod cap) (ν := isotropic) (fun z =>
    (pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) z -
      pairDensity (scaledRate P.c P.q) (feed P v 0) (feed P v 1) z)^2)
  rw [probReal_univ,one_smul] at h
  exact h.le.trans (pair_two P u v)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
