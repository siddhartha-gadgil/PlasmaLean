/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidCalibration

/-! # Uniform rapid-scattering estimate on both pressure faces -/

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

namespace Rapid
open Interface
variable {O : Set Space} {t X₀ X₁ : ℝ}

theorem pressure_faces (g : Radials b y L hi) (pe : 0 < ε)
    (p : 0 ≤ L) (i : Fin 4) (j : PulseSpecies) (pw : 0 < w) :
    ∃ X₀ X₁ : ℝ, 0 ≤ X₀ ∧ 0 ≤ X₁ ∧ ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R Z : Measure Book} {K C : ℝ},
      (∀ m, 0 ≤ α m) → 1 ≤ α i.castSucc.castSucc →
      Measured r y K C → ObservationDomain v W w Λ A D →
      Gross.Tree.Kinetic.Process D r.system i R → Gross.Tree.Kinetic.Process D r.system (position j) Z →
      R.real (reaching (faces v) (SI.light*Λ)) /
          Z.real (Crossing.residents (Gross.region (seedCell v) (SI.light*Λ)) 0) ≤
        combinedPrice X₀ X₁ (α i.castSucc.castSucc) /
          (SI.light * Λ * Gross.initial (seedCell v) j) := by
  obtain ⟨_,_,one,e⟩ := Interface.inner u pe
  obtain ⟨_,_,two,f⟩ := outer u pe
  obtain ⟨X,Y,q,h,first⟩ := calibrated g one (fun _ _ => e.symm ▸
    (scaled_regular u.first).contDiffAt) p i j pw
  obtain ⟨A,B,a,c,last⟩ := calibrated g two (fun _ _ => f.symm ▸
    (scaled_regular u.last).contDiffAt) p i j pw
  refine ⟨X+A,Y+B,add_nonneg q a,add_nonneg h c,?_⟩
  filter_upwards [first,last] with Λ one two W S A₁ D α d r R Z K C ha h m obs law init
  have := law.finite
  refine (div_le_div_of_nonneg_right
    (reaching_union R (frontier (Mollifier.inside v)) (frontier (outsideRegion v)) _) measureReal_nonneg).trans ?_
  rw [add_div]
  refine (add_le_add (one ha h m obs law init) (two ha h m obs law init)).trans_eq ?_
  unfold combinedPrice
  ring

end Rapid
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
