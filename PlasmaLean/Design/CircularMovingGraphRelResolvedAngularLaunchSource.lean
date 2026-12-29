/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSource

/-! # Physical and autonomous identification of the reaction at launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Rel.Kernel.Local.Reaction (Parameters)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {e T N Q : ℝ} {b : Calibrated} {P : Parameters} {s : Sensors}
    {x : Total}
    (a : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta b) (s.gain b P)))


theorem collision_law (v : ∀ᵐ z, Box s.v.M (atPoint x z) ∧ Ceiling fuels P.A (atPoint x z))
    (t : ℝ) : ∀ᵐ z, ∀ᵐ y ∂Species.μ, collision a t x (z,y) = s.law b P (atPoint x z) y := by
  filter_upwards [v,RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t x,
    RelFiber.curry_ae ENNReal.one_ne_top x,Measure.ae_ae_of_ae_prod (collision_ae a t x)]
    with z w g d e
  filter_upwards [g,d,e,s.law_eq b P t w.1,
    combined_eq P (s.theta b) (shift P) w.2 (s.gain b P) t] with y g' d' e' h j
  rw [e',Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Mild.Source.spatial,← g',← d']
  exact j.trans h

theorem collision_fixed
    (v : ∀ᵐ z, Box s.v.M (atPoint x z) ∧ Ceiling fuels P.A (atPoint x z))
    {e' T' N' Q' : ℝ}
    (a' : Mild.Source (charges e') T' (P.loss+shift P) P.A N' Q'
      (combined P (s.theta b) (s.gain b P)))
    (t t' : ℝ) : collision a t x =ᵐ[ν] collision a' t' x := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards [collision_law a v t,collision_law a' v t'] with z d f
  exact (d.and f).mono fun _ h => h.1.trans h.2.symm

theorem collision_mem {t : ℝ} (ht : t ∈ Icc 0 T) (h : Box (P.A+t*N) x) :
    MemLp (collision a t x) 2 ν := by
  have j := (RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe).gain t ht x h
  exact ((Sample.initial_square j).sub
     ((Sample.initial_square h).const_smul (P.loss+shift P))).ae_eq (collision_ae a t x).symm

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
