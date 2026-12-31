/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveDetector

/-! # Uniform removal of the dynamic field behind the front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- In SI units the only magnetic field retained here is the prescribed
static background. The same detector and time are used for both channels. -/
structure Quiet (r : Physical d L hi α K) (D : Set Space) (t η : ℝ) : Prop where
  eMem : MemLp (r.system.E t) 2 (volume.restrict D)
  bMem : MemLp (r.system.B t - background d) 2 (volume.restrict D)
  electric_sq : (∫ z in D, ‖r.system.E t z‖^2) ≤ η^2
  magnetic_sq : (∫ z in D, ‖r.system.B t z - background d z‖^2) ≤ η^2

theorem sensor_error {f g : Space → Space} (h : MemLp g 2 volume)
    (e : (∫ z, ‖g z‖^2) ≤ η^2) (y : g =ᵐ[volume.restrict D] f) :
    MemLp f 2 (volume.restrict D) ∧ (∫ z in D, ‖f z‖^2) ≤ η^2 := by
  refine ⟨(h.mono_measure Measure.restrict_le_self).ae_eq y,?_⟩
  have j : Integrable (fun z => ‖g z‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  apply le_trans _ e
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (setIntegral_le_integral j (ae_of_all _ fun _ => sq_nonneg _))
  filter_upwards [y] with z k
  rw [k]

theorem Approx.quiet {r : Physical d L hi α K} (h : Approx r t η)
    (p : 0 ≤ t) (a : D ⊆ cleared d t) : Quiet r D t η := by
  have q := ae_restrict_of_ae_restrict_of_subset a (cleared_free d p)
  obtain ⟨u,i⟩ := sensor_error (f:=r.system.E t) (D:=D) h.eMem h.electric_sq (by
    filter_upwards [q] with z g
    rw [electricError,Pi.sub_apply,g.1,sub_zero])
  obtain ⟨v,j⟩ := sensor_error (f:=r.system.B t - background d) (D:=D)
    h.bMem h.magnetic_sq (by
      filter_upwards [q] with z g
      rw [magneticError,Pi.sub_apply,g.2,sub_zero])
  exact ⟨u,v,i,j⟩

/-- A single rate threshold for all times and all detectors, including
ones chosen after the rates and the measured solution. There is no
requirement that the entire vessel clear during the pulse. -/
theorem clearing (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, Approx r t η ∧
        ∀ D ⊆ cleared d t, Quiet r D t η := by
  filter_upwards [measured h p] with α g K r t i
  exact ⟨g r t i,fun _ a => (g r t i).quiet i.1 a⟩

theorem after_front (h : Chamber d L hi) (p : 0 < η) (a : D ⊆ cleared d s) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, s ≤ t → Quiet r D t η := by
  filter_upwards [clearing h p] with α g K r t i q
  exact (g r t i).2 _ (a.trans (cleared_mono d q))

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
