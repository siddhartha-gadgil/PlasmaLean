/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateMeasure
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateMesh

/-! # Charge for crossings followed by a long interval without return -/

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

variable {T d₀ : ℝ}

theorem half {t ℓ L₀ : ℝ} (e : 1 ≤ d₀) (h : d₀^2 ≤ t) (p : 0 < L₀)
    (l : 1 ≤ ℓ) (h₀ : 12*L₀ ≤ ℓ) :
    3 * width L₀ d₀ t ℓ ≤ 1/2 := by
  have j : d₀ ≤ t := by nlinarith
  have ht : 0 < t := by linarith
  unfold width
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h₀ ht.le,mul_le_mul_of_nonneg_left j p.le]

theorem majorant (h : Measured r y K C) (f : Surface k v ε W U M₀)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (s : Support b i P) (j : Rapid.Bounds m T)
    (e : 1 ≤ d₀) (h₁ : d₀^2 ≤ α i.castSucc.castSucc) (p : 0 < L₀)
    (h₀ : Rapid.threshold T P i ≤ L₀) (l : 1 ≤ SI.light*Λ)
    (n : 20*L₀ < k.δ*(SI.light*Λ)) (l₁ : 12*L₀ ≤ SI.light*Λ)
    (w₀ : ∀ x ∈ frontier H, (SI.light*Λ)⁻¹ • x ∈ U)
    (gg : ∀ᵐ z ∂R, Encounter.Good H i z) (σ : ℝ) :
    ∃ M : Book → ℝ, Integrable M R ∧
      (∀ᵐ z ∂R, ((Encounter.late H σ (d₀^2 / α i.castSucc.castSucc) z).card : ℝ) ≤ M z) ∧
      (∫ z, M z ∂R) ≤ 108*M₀*L₀*Rapid.density b i/d₀ * (SI.light*Λ)^2 := by
  have := g.finite
  let dt := d₀^2 / α i.castSucc.castSucc
  have q := sized j s.positive.le h₀ e h₁ l n
  refine ⟨_, (debt_integral (R:=R) U (SI.light*Λ) dt (Encounter.mesh dt)).1,
    gg.mono fun _ a => a.charge q.duration.1 σ R w₀, ?_⟩
  refine (measured h f o obs g s j q _).trans ?_
  refine charge_scale (by linarith) e h₁ ENNReal.toReal_nonneg
    (Occupation.amount_nonneg _ _ _) (f.thin _ ⟨?_,half e h₁ p l l₁⟩) measureReal_nonneg
  exact mul_nonneg (by norm_num) q.positive.le

end Passage.Rice.Wait
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
