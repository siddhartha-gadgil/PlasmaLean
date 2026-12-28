/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFubini

/-! # Measurability and addition of the physical trajectory integrals -/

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

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ}

/-- Joint observability of laboratory time and the lifetime condition. -/
theorem lived_meas : MeasurableSet {p : Book × ℝ | p.2 ∈ lived p.1} := by
  have m (a : Stamp) : Measurable (fun p : Book × ℝ => (p.1 a).1) :=
    measurable_fst.comp ((measurable_pi_apply a).comp measurable_fst)
  exact (measurableSet_lt (m first) measurable_snd).inter (measurableSet_le measurable_snd (m last))

/-- Integration along the reconstructed phase is a Borel operation
on histories. Its total definition needs no integrability assumption. -/
theorem along_meas (m : Measurable g) (r s : ℝ) : Measurable (along g r s) := by
  let A := (Prod.snd : Book × ℝ → ℝ) ⁻¹' Ioc r s ∩ {p | p.2 ∈ lived p.1}
  have b : MeasurableSet A := (measurable_snd measurableSet_Ioc).inter lived_meas
  let f := A.indicator (fun p : Book × ℝ => g (recovered p))
  have h : Measurable f := (m.comp recovered_meas).indicator b
  have l : Measurable (fun z : Book => ∫ t, f (z,t)) :=
    (StronglyMeasurable.integral_prod_right (f:=fun z t => f (z,t))
      h.stronglyMeasurable).measurable
  have q : along g r s = fun z : Book => ∫ t, f (z,t) := by
    funext z
    rw [along,lived,← integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc)]
    rfl
  rwa [q]

/-- Additivity of the ordinary time integral over a trajectory. -/
theorem along_add {z : Book} (m : IntegrableOn (fun t => g (travel z t)) (lived z))
    (j : r ≤ s) (k : s ≤ t) :
    along g r t z = along g r s z + along g s t z := by
  have h : Disjoint (Ioc r s) (Ioc s t) :=
    Set.disjoint_left.mpr (fun _ a b => b.1.not_ge a.2)
  have e : Integrable (fun t => g (travel z t)) (volume.restrict (lived z)) := m
  unfold along
  rw [← Measure.restrict_restrict measurableSet_Ioc,← Measure.restrict_restrict measurableSet_Ioc,
    ← Measure.restrict_restrict measurableSet_Ioc,← Ioc_union_Ioc_eq_Ioc j k,
    setIntegral_union h measurableSet_Ioc e.integrableOn e.integrableOn]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
