/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidBudget

/-! # A common length threshold for arbitrary scattering rates -/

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


variable {Z : ℝ}

structure Valid (b : Family J x (Spatial.chargeUnit ε) M 10)
    (k : Collar B) (W U H : Set Space) (M₀ Z w Λ : ℝ) : Prop where
  low : Magnetic.Ready k v ε W U M₀ w Λ b
  length : 1 ≤ SI.light*Λ
  high : ∀ j, ∃ L₀ > (0:ℝ), Fits k L₀ (SI.light*Λ) ∧ price b k j H M₀ L₀ ≤ Z ∧
    (Support b (position j) (radius b (position j)) →
      Ready k (position j) (radius b (position j)) L₀)

theorem Budget.valid (a : Budget b k W U H M₀ Z) (w : ℝ) :
    ∀ᶠ Λ in atTop, Valid b k W U H M₀ Z w Λ := by
  have w₀ : ∀ᶠ Λ in atTop, ∀ j, ∃ L₀ > (0:ℝ), Fits k L₀ (SI.light*Λ) ∧
      price b k j H M₀ L₀ ≤ Z ∧
      (Support b (position j) (radius b (position j)) →
        Ready k (position j) (radius b (position j)) L₀) := by
    refine eventually_thermal (fun j => ?_)
    obtain ⟨L,p,q⟩ := a.width j
    filter_upwards [eventually_fits k L] with Λ f
    exact ⟨L,p,f,q⟩
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [a.geom.ready w b,g.eventually (eventually_ge_atTop 1),w₀] with Λ r l p
  exact ⟨r,l,p⟩

def scale (j : PulseSpecies) (α : Fin 6 → ℝ) (ℓ : ℝ) :=
  reduction (α (position j).castSucc.castSucc) * ℓ

theorem Valid.contacts (s : Valid b k W U H M₀ Z w Λ)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (a : 0 ≤ α (position j).castSucc.castSucc)
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    AllContacts R U H (SI.light*Λ) (Z / scale j α (SI.light*Λ)) := by
  obtain ⟨L,p,f,u,g₁⟩ := s.high j
  have t := zero_lt_one.trans_le (one_le_reduction (α (position j).castSucc.castSucc))
  exact (bound s.low h obs g a p g₁ s.length f me vol sh).mono
    (div_le_div_of_nonneg_right u (mul_pos t (mul_pos light_pos d.length)).le)

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
