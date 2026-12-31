/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastExterior
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLateral
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformFrames

/-! # Control of each translated slice by the phase tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Discrepancy Discrepancy.Comparison
open Average (Spacetime)
open Pulse.Sample Pulse.Transport
open Pulse.Discrepancy.Uniform

/-- A bound for one species on any restricted spatial and momentum domains. -/
theorem slot_estimate {U : Point → ℝ} {X K : Set Space}
    (b : Integrable U ((volume.restrict X).prod (volume.restrict K)))
    (c : Space) (i : Fin 6) (y : Total)
    (a : ∀ᵐ x : Space, ∀ᵐ v : Space, |U (x,v)| ≤ ‖y (x+c,i,v)‖) :
    (∫ z, |U z| ∂(volume.restrict X).prod (volume.restrict K)) ≤ ‖y‖ := by
  have l := (L1.integrable_coeFn y).norm
  have f := measurePreserving_add_right (volume : Measure Space) c
  let g := fun x : Space => ∫ v, ‖y (x+c,v)‖ ∂Species.μ
  have d : Integrable g := f.integrable_comp_of_integrable l.integral_prod_left
  rw [L1.norm_eq_integral_norm,integral_prod _ l,← integral_add_right_eq_self
    (fun x => ∫ v, ‖y (x,v)‖ ∂Species.μ) c,integral_prod _ b.abs]
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (μ:=volume) (s:=X))
    (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) d)
  apply integral_mono_ae b.abs.integral_prod_left d.integrableOn
  filter_upwards [ae_restrict_of_ae a,ae_restrict_of_ae (f.quasiMeasurePreserving.ae
    l.prod_right_ae),b.abs.prod_right_ae] with x h r j
  change Integrable (fun v => ‖y (x+c,v)‖) (Measure.count.prod volume) at r
  have t := Measure.ae_count_iff.mp r.prod_right_ae i
  have p := integral_mono_ae j (t.integrableOn (s:=K))
    (ae_restrict_of_ae h)
  apply p.trans
  refine le_trans (integral_mono_measure (Measure.restrict_le_self (μ:=volume) (s:=K))
    (ae_of_all _ fun _ => norm_nonneg _) t) ?_
  unfold g
  rw [integral_prod _ r,integral_count]
  exact Finset.single_le_sum (f:=fun i => ∫ v : Space, ‖y (x+c,i,v)‖)
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)


end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
