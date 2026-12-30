/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidResidence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateTotal

/-! # Strip inventory and occupation densities -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

namespace Passage.Rice.Wait

theorem initial (h : d.Preserved y r.cells)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) (s : H ⊆ D) (u : volume H ≠ ⊤) :
    (Gross.Tree.Kinetic.incoming D r.system i 0 10).real {s | s.2.1 ∈ H} =
      volume.real H * (entryDensity b i).toReal := by
  have m₀ : MeasurableSet {s : Gross.Tree.Kinetic.State | s.2.1 ∈ H} :=
    m.preimage measurable_snd.fst
  rw [Measure.real,Gross.Tree.Kinetic.incoming,← g.entries,Measure.map_apply (measurable_pi_apply first) m₀]
  change (R (arriving H)).toReal = _
  rw [density_entries h g m q s u,ENNReal.toReal_mul]
  rfl

theorem activity (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) (s : H ⊆ D)
    (i : Fin 4) :
    (Gross.Tree.Kinetic.occupied D r.system i 0 10).real {s | s.2.1 ∈ H} =
      volume.real H * Occupation.amount x i 0 := by
  have m₀ : MeasurableSet {s : Gross.Tree.Kinetic.State | s.2.1 ∈ H} :=
    m.preimage measurable_snd.fst
  have k := Occupation.charge_integral r h reg m q i 1 0 0
  have e : Occupation.charge r.system H i 1 0 0 =
      {s : Gross.Tree.Kinetic.State | s.2.1 ∈ H}.indicator (fun _ => (1:ℝ)) := by
    ext s
    simp [Occupation.charge,Set.indicator]
  rw [e,integral_indicator m₀,setIntegral_const,smul_eq_mul,mul_one,
    inter_eq_self_of_subset_left s] at k
  simpa only [Occupation.cost,zero_mul,one_mul,add_zero] using k

end Passage.Rice.Wait
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
