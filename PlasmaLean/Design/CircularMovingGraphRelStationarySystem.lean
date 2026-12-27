/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryProduct
public import PlasmaLean.Design.CircularMovingGraphRelStationaryThermal

/-! # All homogeneous species on the same relativistic trajectory -/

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

/-- The six weak homogeneous evolution laws on a single pulse. Applying
`SpeciesEquation.weak` inserts the Lorentz and angular operators for a given
test, charge, field history and radial collision frequency. -/
theorem species_equations :
    SpeciesEquation z.deuterons Collision.D z.deuteronSource ∧
    SpeciesEquation z.tritons Collision.T z.tritonSource ∧
    SpeciesEquation z.helium Collision.A z.fastSource ∧
    SpeciesEquation z.slow Collision.A z.slowSource ∧
    SpeciesEquation z.electronFlow (restEnergy Bosch.electron) z.electronSource ∧
    SpeciesEquation z.neutral Collision.N z.neutralSource :=
  ⟨z.deuteron_equation,z.triton_equation,z.fast_equation,z.slow_equation,
    z.electron_equation,z.neutron_equation⟩

/-- Direct local conservation of the charge by the reaction sources.
The same incident event functional occurs in the three nuclear channels.
Transfer exactly cancels between the two helium populations. -/
theorem source_charge {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) :
    z.deuteronSource (fun _ => 1) t + z.tritonSource (fun _ => 1) t +
      2 * z.fastSource (fun _ => 1) t + 2 * z.slowSource (fun _ => 1) t -
      z.electronSource (fun _ => 1) t = 0 := by
  simp only [deuteronSource,tritonSource,fastSource,slowSource,electronSource,
    birthTest,z.electronFlow_eq h,electrons,integral_const,smul_eq_mul,mul_one,
    probReal_univ,Control.source,sub_self,mul_zero,add_zero,sub_zero]
  ring

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
