/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidRates

/-! # Rate-independent thresholds and attenuation at high scattering -/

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

namespace Rapid


variable {Z : ℝ} {Q : Fin 4 → Measure Book}

theorem Rates.both (a : Rates v ℓ Z α Q) (p : 0 < ℓ) (q : 0 ≤ Z)
    (e : Z / ℓ ≤ t) : Both v ℓ t Q := by
  have u (j : PulseSpecies) : Z / scale j α ℓ ≤ t :=
    (div_le_div_of_nonneg_left q p (le_mul_of_one_le_left p.le
      (one_le_reduction _))).trans e
  exact ⟨fun j => (a.inner j).mono (u j),fun j => (a.outer j).mono (u j)⟩

theorem high_limit (Z : ℝ) (p : 0 < ℓ) :
    Tendsto (fun a => Z / (reduction a * ℓ)) atTop (𝓝 0) := by
  have g : Tendsto reduction atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono ?_ tendsto_id)
    exact fun x => le_max_right (1:ℝ) x
  exact tendsto_const_nhds.div_atTop (g.atTop_mul_const p)

theorem lengths {m : Collar (supportField v ε)} {k : Collar (supportField v ε)}
    {M₁ M₂ : ℝ} (b : Family J x (Spatial.chargeUnit ε) M 10)
    (i : Surface k v ε W (firstMark v) M₁) (o : Surface m v ε W (secondMark v) M₂)
    (pk : Probes k) (pm : Probes m) :
    ∃ Z > (0:ℝ), ∀ w, ∀ᶠ Λ in atTop, Devices b W Z w Λ := by
  obtain ⟨V,a,u⟩ := plan k b (core v.pair.R v.pair.z) i pk
  obtain ⟨Z,q,r⟩ := plan m b (core v.pair.S v.pair.w) o pm
  refine ⟨max V Z,a.trans_le (le_max_left _ _),?_⟩
  intro w
  filter_upwards [(u.mono (le_max_left _ Z)).valid w,
    (r.mono (le_max_right V _)).valid w] with Λ x y
  exact ⟨⟨k,M₁,x⟩,⟨m,M₂,y⟩⟩

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
