/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageIndicators
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllPatch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllUpper

/-! # Simultaneous sharp contact estimates for all four thermal species -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}

variable {α₀ L₀ H₀ l joules : ℝ} {Q : Fin 4 → Measure Book}
    {X : Gross.Angle → Space} {T : Set Space}

theorem Patch.thermal (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (W : Set Space) (i : Fin 4) :
    ∃ H > (0:ℝ), Adequate r₀ v x ε W i H := by
  obtain ⟨E,p,e⟩ := r₀.lower_all (v:=v) ck x i
  refine r₀.adequate ck f x W i p ?_
  intro w Λ L F M A D S u J y hi b α d r
  exact e r

/-- A geometric size certificate, chosen without knowing the rates
or selecting any solution of the coupled equations. -/
def ReadyAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W U : Set Space)
    (w Λ L₀ H₀ : ℝ) :=
  ∀ {L F K C : ℝ} {A D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Book},
    Measured r y K C → ObservationDomain v W w Λ A D →
    (∀ i, Process D r.system i (Q i)) → (∀ i, 0 ≤ α i) →
    Counts Q U α (SI.light*Λ) L₀ H₀

theorem Patch.ready (r₀ : Patch k U) {M₀ : ℝ} (s : Surface k v ε W U M₀)
    (b : Family J x (Spatial.chargeUnit ε) M 10) :
    ∃ L₀ > (0:ℝ), ∃ H₀ > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, ReadyAt b W U w Λ L₀ H₀ := by
  obtain ⟨H,q,f⟩ := upper_all s b
  choose L pos a using r₀.thermal s.smooth s.geom x W
  obtain ⟨j,_,small⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  refine ⟨L j,pos j,H,q,?_⟩
  intro w
  have m : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [f w,s.safe w,m.eventually (eventually_ge_atTop 1),r₀.only] with Λ up o l tag
  intro L F K C A D S y hi α d r Q h obs paths p i
  have lo := a i h obs o (paths i) l (p _) tag
  refine ⟨le_trans ?_ lo,up h obs (paths i) (p _)⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (small i (Finset.mem_univ _)) (Real.sqrt_nonneg _))
    (sq_nonneg _)

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
