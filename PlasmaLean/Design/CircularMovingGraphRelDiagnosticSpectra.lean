/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticThreshold

/-! # The combined-spectrum reading equals the physical fast inventory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

variable {k t c N : ℝ} {a : Preparation} {z : Zone a c N}
    {q : Space → ℝ} (r : Response q)

include r

theorem Response.ash (z : Zone a c N) (t : ℝ) :
    ∀ᵐ p ∂speciesLaw z 3 t, q p = 0 := by
  change ∀ᵐ p ∂z.slow t, q p = 0
  exact Measure.smul_absolutelyContinuous.ae_le
    (a.p.ash.support.mono fun p hp => r.low p hp)

theorem Response.product (z : Zone a c N) (t : ℝ) :
    ∀ᵐ p ∂speciesLaw z 4 t, q p = 1 :=
  (product_support a.ht z.d t).1.mono fun p hp => r.high p hp

theorem Response.integrable (u : Mild.Cell) (i : Fin 6) :
    Integrable (fun p => u (i,p) * q p) := by
  refine (Change.Comparison.slot_int u i).mul_bdd r.measurable.aestronglyMeasurable (c:=1) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (r.range p).1]
  exact (r.range p).2

theorem Response.exact {u : Mild.Cell} (m : Measurements z u t) :
    detected q (ReactionLaw.population k u) = helium (ReactionLaw.population k u) := by
  have a₃ : (∫ p, q p ∂speciesLaw z 3 t) = 0 :=
    integral_eq_zero_of_ae (r.ash z t)
  have a₄ : (∫ p, q p ∂speciesLaw z 4 t) = (speciesLaw z 4 t).real univ := by
    rw [integral_congr_ae (show q =ᵐ[speciesLaw z 4 t] (fun _ => 1) from r.product z t),
      integral_const,smul_eq_mul,mul_one]
  rw [detected,helium,count_eq,m.number]
  simp only [ReactionLaw.population,← mul_add,mul_assoc k⁻¹,add_mul]
  rw [integral_const_mul,integral_add (r.integrable u 3) (r.integrable u 4),
    m 3 q r.measurable,m 4 q r.measurable,a₃,a₄,mul_zero,zero_add]

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
