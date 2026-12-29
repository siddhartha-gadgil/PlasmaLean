/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHalf

/-! # One kinetic law across the complete band of protected spheres -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

open Crossing
variable {P : Measure Gross.Tree.Kinetic.Book}

omit h k in
/-- A physical sphere is the image of its reference chart, including
the physical centre displacement. -/
theorem chart_scaled (U : Space) (D R : ℝ) :
    D • Gross.sphereChart U R = Gross.sphereChart (D • U) (D*R) := by
  funext q
  simp [Gross.sphereChart,Gross.resize,smul_add,mul_smul]

theorem sphere_budget (s : r.Survey l frac joules) (pl : 0 < l)
    (fit : v.Fits U δ) (g : ρ ∈ Icc l δ) (j : PulseSpecies)
    (d₀ : Gross.Tree.Kinetic.Dynamics D r.system (position j) P) :
    let C := SI.light*Λ
    P (Crossing.exits (C • U) (C*ρ) I) ≤ ENNReal.ofReal (frac/2) * P (residents (ball (C • U) (C*ρ)) 0) := by
  have p := mul_pos light_pos d.length
  have m : (SI.light*Λ)*ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ) :=
    ⟨mul_pos p (pl.trans_le g.1),mul_le_mul_of_nonneg_left g.2 p.le⟩
  have a := (s.spheres U δ fit ρ g).limited.count j I Subset.rfl measurableSet_Icc
  rw [chart_scaled,Gross.region,Dilation.scaled_region p,Gross.scale_ball p] at a
  exact r.half_gross h k m.1 (r.physical_ball h fit m) j d₀ a

/-- The physical dynamics carry one bound for every admissible ball.
The denominator is an actual initial history count in that ball. -/
theorem thermal_budget (s : r.Survey l frac joules) (pl : 0 < l) (j : PulseSpecies)
    (p : 0 ≤ α (position j).castSucc.castSucc) :
    ∃ P B, Gross.Tree.Kinetic.WeakSDE D r.system (position j) P B ∧
      ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
        let C := SI.light*Λ
        P (Crossing.exits (C • U) (C*ρ) I) ≤ ENNReal.ofReal (frac/2) *
          P (residents (ball (C • U) (C*ρ)) 0) := by
  obtain ⟨P,B,g⟩ := r.kinetic_sde h k (position j) p
  exact ⟨P,B,g,fun _ _ f _ m => r.sphere_budget h k s pl f m j g.toDynamics⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
