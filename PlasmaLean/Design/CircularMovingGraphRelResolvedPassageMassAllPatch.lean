/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllReadout

/-! # Integrated lower estimate including thermal helium formed after launch -/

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

/-- All four thermal populations occur already on a common interior
time interval. The constant precedes both lengths and all rates. -/
theorem Patch.lower_all (r₀ : Patch k U) (ck : Smooth k) (x : Zone v.a c 1) (i : Fin 4) :
    ∃ C > (0 : ℝ), ∀ {ε M w Λ L F : ℝ} {W A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      (r : Measurement d), d.Preserved y r.cells → ObservationDomain v W w Λ A D →
        expand Λ k.Ω ⊆ shieldInner v W w Λ →
          ∀ t : ℝ, 1 ≤ t → ∀ {ψ κ N}, Stairs ψ κ N → ∀ᶠ m in atTop,
            Integrable (displayed r₀ i (SI.light*Λ) t (ψ m))
              (occupied D r.system i 0 10) →
            C/Real.sqrt t * (SI.light*Λ)^2 ≤
              ∫ s, displayed r₀ i (SI.light*Λ) t (ψ m) s
                ∂occupied D r.system i 0 10 := by
  obtain ⟨band⟩ := thermal_band x i r₀.regular
  obtain ⟨V,o,m,sub,loc⟩ := r₀.neighbourhood ck band.tolerance
  obtain ⟨c₂,q,l⟩ := r₀.slices ck o m
  refine ⟨band.speed/2 * band.count * c₂,mul_pos (mul_pos (half_pos band.moving) band.positive) q,?_⟩
  intro ε M w Λ L F W A D S u J y hi b α d r h obs core t ht ψ κ N s
  filter_upwards [l s,s.cos_bound ((SI.light*Λ)*Real.sqrt t)] with m wgt cos ig
  exact r₀.readout_all ck i band q o sub loc r h obs core ht (s.regular m)
    (s.slope m) cos wgt ig

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
