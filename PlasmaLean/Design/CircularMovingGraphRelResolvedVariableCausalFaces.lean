/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableConeVolume

/-! # Causal bound on all pressure contacts independent of the angular strengths -/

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


/-- For arbitrary incident pulses every history entering one pressure
interface is charged only once against a single launch or birth. -/
theorem single_face (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (o : Surface O) :
    ∃ H ≥ (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S w F D}
      {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      (r : Measurement d) {R : Measure Book} {i : Fin 4},
      Cuts.Regular D → Gross.Tree.Kinetic.Process D r.system i R →
      R.real (reaching (frontier O) (SI.light*Λ)) ≤ (SI.light*Λ)^2 * H := by
  obtain ⟨N,Q,h⟩ := birth_bound b L
  obtain ⟨G,p,e⟩ := cone_volume o
  refine ⟨G*entryCap (b.P.A+10*b.N) L N Q,
    mul_nonneg p.le (entryCap_nonneg _ _ _ _),?_⟩
  filter_upwards [e] with Λ j W S w F D hi α d r R i reg law
  refine (causal_contact law (mul_pos light_pos d.length) _).trans ?_
  refine (incoming_ceiling r h reg (cone_meas _ _) i law).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (j D) (entryCap_nonneg _ _ _ _)

theorem causal_faces (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    ∃ H ≥ (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S w F D}
      {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      (r : Measurement d) {R : Fin 4 → Measure Book},
      Cuts.Regular D → (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      faceCount v R (SI.light*Λ) ≤ (SI.light*Λ)^2 * H := by
  obtain ⟨P,p,h⟩ := single_face b L (innerFace v)
  obtain ⟨Q,q,g⟩ := single_face b L (outerFace v)
  refine ⟨4*(P+Q),by positivity,?_⟩
  filter_upwards [h,g] with Λ j k W S w F D hi α d r R reg law
  have u (i : Fin 4) : (R i).real (reaching (faces v) (SI.light*Λ)) ≤
      (SI.light*Λ)^2 * P + (SI.light*Λ)^2 * Q := by
    have := (law i).finite
    exact (reaching_union _ _ _ _).trans (add_le_add
      (j r reg (law i)) (k r reg (law i)))
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => u i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
