/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingCyclotron
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePhase
public import PlasmaLean.Design.CircularMovingGraphRelGyroRecord

/-! # Additional electron losses measured on the same kinetic cells -/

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


open Rel.Transfer Device

namespace Cooling
variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

/-- The same exceptional set of positions works for all loss levels
at each physical time. Both protected pressure regions are included. -/
def protectedRegion (d : Device τ b) (Λ : ℝ) : Set Space :=
  (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) \ collar d.v (SI.light*Λ) (SI.light*13)

theorem allowance (pl : 0 < Λ) (hc : P.c = c) (hq : P.q = 0.01) {t : ℝ} (h : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume.restrict (protectedRegion d Λ),
      ∀ L ∈ Icc (0:ℝ) 111014.81896986, Accepts d.a.p P (r.phase t z) L := by
  have m : MeasurableSet (protectedRegion d Λ) :=
    (d.v.dom.oo.measurableSet.preimage (back_meas _)).diff
      (collar_compact d.v (mul_pos light_pos pl) _).measurableSet
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae (r.phase_off h)] with z e j L u
  have a := j e.2
  by_cases i : Dilation.back (SI.light*Λ) z ∈ core d.v.R d.v.z
  · rw [a.first i]
    exact accepts _ hc hq h u
  · rw [a.second e.1 i]
    exact accepts _ hc hq h u

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
