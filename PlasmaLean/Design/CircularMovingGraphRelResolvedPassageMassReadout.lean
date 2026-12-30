/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositiveFlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassNeighbourhood
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassArea
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitDomain

/-! # Area lower bound for a calibrated patch at a fixed rate -/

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

variable {j : PulseSpecies}

theorem Patch.readout (r₀ : Patch k U) (ck : Smooth k) (j : PulseSpecies)
    (band : Band x j (Rapid.normal r₀.m r₀.origin))
    {C c₂ : ℝ} (p : 0 < C)
    (vel : ∀ p ∈ ball band.centre band.radius, ∀ m : Space,
      dist m (Rapid.normal r₀.m r₀.origin) < band.ε → ∀ t : ℝ, 1 ≤ t →
        C ≤ t * Rapid.weight (position j) t p * ⟪p,m⟫ * ⟪SI.speed (position j) p,m⟫)
    (o : IsOpen V) (sub : V ⊆ k.Ω)
    (locality : ∀ z ∈ V, r₀.η z = 1 ∧
      dist (Rapid.normal r₀.m z) (Rapid.normal r₀.m r₀.origin) < band.ε)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (obs : ObservationDomain v W w Λ A D)
    (core : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (ht : 1 ≤ t) {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f)
    (slope : ∀ z, 0 ≤ deriv f z)
    (cos : ∀ z, deriv f z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (((SI.light*Λ)*Real.sqrt t)*z))
    (weight : ENNReal.ofReal c₂ ≤ ∫⁻ z in V, ENNReal.ofReal (deriv f (r₀.m.localize k.h z)))
    (ig : Integrable (displayed r₀ (position j) (SI.light*Λ) t f)
      (occupied D r.system (position j) 0 10)) :
    (C/2 * band.κ * c₂) / Real.sqrt t * (SI.light*Λ)^2 ≤
      ∫ u, displayed r₀ (position j) (SI.light*Λ) t f u
        ∂occupied D r.system (position j) 0 10 := by
  have q : Gross.region V (SI.light*Λ) ⊆ protectedSI v W w Λ := by
    rintro _ ⟨z,hz,rfl⟩
    exact physical_region d.length core ⟨z,sub hz,rfl⟩
  have l := mul_pos light_pos d.length
  have mf : Measurable (fun z => deriv f (r₀.m.localize k.h z)) :=
    ((s.continuous_deriv (by simp)).comp (r₀.m.regular ck.level).continuous).measurable
  have a : 0 ≤ C/(2*Real.sqrt t) := by positivity
  rw [show C/2 * band.κ * c₂ / Real.sqrt t = C/(2*Real.sqrt t) * band.κ * c₂ by ring]
  refine band.area r h obs.regular o.measurableSet q (q.trans obs.inner) mf a weight ig
    (ae_of_all _ (displayed_nonneg l ht slope cos r₀ (position j))) ?_
  filter_upwards with u hz hp
  rw [region_eq l] at hz
  obtain ⟨one,near⟩ := locality _ hz
  exact displayed_floor r₀ (position j) u l ht slope cos p.le one
    (vel _ hp _ near t ht)

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
