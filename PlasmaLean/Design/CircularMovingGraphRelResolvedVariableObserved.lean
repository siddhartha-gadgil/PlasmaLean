/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableInterfaces

/-! # On one measured representative with all four Brownian realizations -/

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

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}

/-- The cap applies to every choice of the four thermal process laws.
Brownian realizations are supplied with the same measured pulse. -/
structure Observed (r : Measurement d) (v₀ : Zone v.a c 0.9) (D : Set Space)
    (R : Fin 4 → Measure Book) (f K C : ℝ) : Prop where
  measured : Measured r v₀ K C
  law : ∀ i, ∃ Z, WeakSDE D r.system i (R i) Z
  summary : Summary v R (SI.light*Λ) f

theorem observed (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) (p : 0 ≤ L) (ql : b.Q < L) (lf : L ≤ F)
    (hi : Rel.Collision.A+7000 ≤ F) (goal : 0 < frac) :
    ∃ K C : ℝ, ∀ w > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S}
      (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)),
      ToriClear v W w Λ → ∀ {A D}, ObservationDomain v W w Λ A D →
      ∃ r : Measurement d, ∃ R, Observed r y D R frac K C := by
  obtain ⟨g⟩ := radials b cover ql lf hi
  obtain ⟨K,C,_,_,h⟩ := measured b cover ha ql lf hi
  refine ⟨K,C,?_⟩
  intro w pw
  filter_upwards [h w pw,both g pe K p ha pw goal] with Λ h₀ cap W S d clear A D obs
  obtain ⟨r,m⟩ := h₀ d clear
  choose R law using fun i => r.kinetic_sde m.preserved obs i (ha _)
  exact ⟨r,R,m,law,cap m obs (fun i => (law i).elim fun _ z => z.toProcess)⟩

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
