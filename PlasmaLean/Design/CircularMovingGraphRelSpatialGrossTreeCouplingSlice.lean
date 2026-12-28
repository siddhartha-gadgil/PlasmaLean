/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingDrift

/-! # Identifying the time derivative of a measured tensor on each slice -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- Expanding the measured generator and the signed source before integration. -/
theorem expanded (y : SI.System W) (i : Fin 4) (α : ℝ → ℝ) (φ ψ : Space → ℝ)
    (t : ℝ) (z : PairSpace) :
    plasma y i (t,z) * (tensor y i α φ ψ).2.1 (t,z) +
        signed y i (t,z) * (tensor y i α φ ψ).1 (t,z) =
      deriv α t * (density y i 1 t z * pairRead φ ψ z) +
        α t * (density y i 1 t z * generator y i φ ψ t z + reaction y i φ ψ t z) := by
  simp only [plasma,signed,tensor,reaction,pairRead,part]
  ring

/-- At each deterministic time the measured rate integrand agrees with
the space-time tensor expression, including births and removals. -/
theorem at_time (d : Regular D) (p : KineticBalance D y i R)
    (α : ℝ → ℝ) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (k : t ∈ I) :
    (∫ z, plasma y i (t,z) * (tensor y i α φ ψ).2.1 (t,z) +
        signed y i (t,z) * (tensor y i α φ ψ).1 (t,z) ∂phaseBox D y i) =
      deriv α t * reward R i φ ψ t + α t * rate R y i φ ψ t := by
  have m : Measurable (pairRead φ ψ) :=
    (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  have a := (p.pair_integrable k m).mp (p.reward_integrable d f.continuous g k)
  have b := (generator_integral d y i f g t).1
  have c := (p.integrable _ _ f g t k).2
  simp_rw [expanded]
  have h : Integrable (fun z => density y i 1 t z * generator y i φ ψ t z +
      reaction y i φ ψ t z) (phaseBox D y i) := b.add c
  rw [integral_add (a.const_mul _) (h.const_mul _),
    integral_const_mul,integral_const_mul,integral_add b c,
    reward,p.pair_integral k m,rate,drift,p.pair_integral k (generator_meas y i f g t)]
  rfl

/-- Space-time integration recovers the exact change of the measured
tensor over the slab. -/
theorem change_integral (d : Regular D) (p : KineticBalance D y i R)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (j : r ∈ I) (k : s ∈ I) (l : r ≤ s)
    (h : Integrable (fun z => signed y i z * (tensor y i α φ ψ).1 z) (box D y i r s)) :
    (∫ z, plasma y i z * (tensor y i α φ ψ).2.1 z +
      signed y i z * (tensor y i α φ ψ).1 z ∂box D y i r s) =
    (∫ z, (tensor y i α φ ψ).1 z ∂sample D y i s) -
      ∫ z, (tensor y i α φ ψ).1 z ∂sample D y i r := by
  have := phase_finite d y i
  have v := (occupied_identity d y i r s _).1.mp (tensor_int d y i a f g r s)
  rw [sample_integral p a f g k,sample_integral p a f g j,weighted p a f g j k l,
    intervalIntegral.integral_of_le l,box,integral_prod (fun z => plasma y i z * (tensor y i α φ ψ).2.1 z +
      signed y i z * (tensor y i α φ ψ).1 z) (v.add h)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t w
  exact at_time d p α f g (uIcc_subset_Icc j k (by rw [uIcc_of_le l]; exact Ioc_subset_Icc_self w))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
