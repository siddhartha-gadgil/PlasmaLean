/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableExposurePrice

/-! # Integrated changing-field count on a finite-regularity collar -/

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
theorem count (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (s : RegularCollar k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (obs : ObservationDomain v W w Λ A D) (g : Gross.Tree.Kinetic.Process D r.system i R)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (v₀ : Speed i L V)
    (p₀ : 0 < a₀) (n : Window k i (SI.light*Λ) L (a₀/(SI.light*Λ)))
    (q : 0 ≤ α i.castSucc.castSucc) (j : BirthBound b L N Q)
    (a : launchCost r k D (a₀/(SI.light*Λ)) ξ)
    (area : volume.real (shell k (SI.light*Λ) (a₀/(SI.light*Λ)) ∩ D) ≤ (SI.light*Λ)^2 * H) :
    R.real (reaching U (SI.light*Λ)) ≤
      (SI.light*Λ) * driftPrice k i L V a₀ (b.P.A+10*b.N) H +
      (SI.light*Λ)^2 * dynamicPrice b k i L V a₀ (α i.castSucc.castSucc) N Q η ζ ξ H := by
  have l := mul_pos light_pos d.length
  have q₀ : ∀ z, 0 ≤ frequency r.system i z := by
    intro z
    rw [frequency,r.rate_eq]
    positivity
  have o := actual_zone r obs.regular i k (SI.light*Λ)
  have z := occupied_entry obs.regular g (closed_zone k _ _) o
  have m := regular_local obs.regular s c u g l p d₀ v₀ n (ae_of_all _ q₀) z o
  have m₀ := shell_meas k (SI.light*Λ) (a₀/(SI.light*Λ))
  have b₀ := (incoming_ceiling r j obs.regular m₀ i g).trans
    (mul_le_mul_of_nonneg_right area (entryCap_nonneg _ _ _ _))
  have b₁ := (motion_upper r obs.regular l p d₀ n.1 k i q).trans
    (mul_le_mul_of_nonneg_right area (motionDensity_nonneg k i l p d₀ n.1 q _))
  have b₂ := mul_le_mul_of_nonneg_left (observed_exposure h t obs v₀ n a area)
    (forceWeight_nonneg k l n.1)
  refine (m.trans (add_le_add b₀ (add_le_add b₁ b₂))).trans_eq ?_
  rw [← changing_scale b k i l p₀]
  unfold changing
  rw [error_scale k l p₀]
  congr 2
  unfold forceWeight exposurePrice errorTerm
  field_simp

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
