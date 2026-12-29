/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRadius

/-! # An SI kinetic observer for a single slot of the six-species run -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {P : Parameters} {b : Calibrated} {M L R : ℝ} {W : Set Space}
    {w : ℝ → Space → Mild.Cell} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {g : Fin 6 → Spacetime → Space → ℝ} {G : Total}
    {A : PhaseMoment.Field Space} {i : Fin 6} {α q : Fin 6 → ℝ}


/-- A capped SI phase equation with its two measured distributions,
its Lorentz field, and the angular law of the original species. -/
structure Daughter (u : Cuts.Capped W) (b : Calibrated) (P : Parameters)
    (w : ℝ → Space → Mild.Cell) (i : Fin 6) (A : PhaseMoment.Field Space)
    (a : ℝ) : Prop where
  phase : ∀ t x, Spatial.Matches u.R i
    (fun z => 10^20 * w t (Spatial.back x) z) (u.f t x)
  source : ∀ t x, Spatial.Matches u.R i
    (fun z => 10^20 * rawLaw b P (w t (Spatial.back x)) z) (u.S t x)
  velocity : u.V = restoreVelocity (V (masses i))
  acceleration : u.A = A
  scattering : ∀ h p, u.Ω h p = (a/‖p‖^3) * Bath.AngleTest.lap h p

/-- The given acceleration represents the correct slot of the
Maxwell evolution on the measurement region. -/
structure Reads (W : Set Space) (i : Fin 6) (A : PhaseMoment.Field Space)
    (e : ℝ) (U : MaxwellGroup.State) (H : Space → Space)
    (J : ℝ → MaxwellGroup.State) : Prop where
  meas : Measurable fun z : (ℝ × Space) × Space => A z.1.1 z.1.2 z.2
  bd : ∀ R > 0, ∃ T : ℝ, ∀ t x, ∀ᵐ p ∂PhaseMoment.cap R, ‖A t x p‖ ≤ T
  fields : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ x, x ∈ meterSet W → ∀ p,
    let Y := forced U (fun s => -J s) t x
    A t (SI.light • x) p = e • (readE Y + cross (V (masses i) p) (readB Y + H x))

/-- A neutral slot reads the zero acceleration for arbitrary fields. -/
theorem reads_neutral : Reads W 5 0 0 U H J := by
  refine ⟨measurable_const,fun _ _ => ⟨0,fun _ _ => ae_of_all _ fun _ => le_of_eq norm_zero⟩,?_⟩
  exact ae_of_all _ (fun _ => ae_of_all _ (fun _ _ _ => (zero_smul _ _).symm))

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
