/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidPrice

/-! # Separate particle and field costs for the high-rate contact law -/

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

def areaPrice (b : Family J x (Spatial.chargeUnit ε) M 10) (L N Q H : ℝ) :=
  H * (entryCap (b.P.A+10*b.N) L N Q + powerCap (b.P.A+10*b.N) L 0)

theorem estimated (h : ExactFields r K) (f : r.Bulk η ζ Θ)
    (u : U ⊆ k.sheet) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (cert : Moving k i L a₀) (v₀ : Speed i L V) (j : BirthBound b L N Q)
    (l : 1 ≤ SI.light*Λ) (p : 1 ≤ t) (eq : α i.castSucc.castSucc = t)
    (n : Window k i (SI.light*Λ) 0 ρ) (s : a₀ ≤ Real.sqrt t * ((SI.light*Λ)*ρ))
    (a : launchCost r k D ρ ξ)
    (area : volume.real (shell k (SI.light*Λ) ρ ∩ D) ≤
      (SI.light*Λ)^2 * (H / Real.sqrt t)) :
    R.real (reaching U (SI.light*Λ)) ≤ (SI.light*Λ)^2 *
      combinedPrice (areaPrice b L N Q H) (exposurePrice b L V η ζ ξ H) t := by
  have q₀ : ∀ z, frequency r.system i z = t/‖z.2.2‖^3 := by
    intro z
    rw [frequency,r.rate_eq,eq]
  have o := actual_zone r obs.regular i k (SI.light*Λ)
  have z := occupied_entry obs.regular g (closed_zone k _ _) o
  have m := cert obs.regular u g l p n.1 s n.2.2 q₀ z o

  have m₀ := shell_meas k (SI.light*Λ) ρ
  have b₀ := (incoming_ceiling r j obs.regular m₀ i g).trans
    (mul_le_mul_of_nonneg_right area (entryCap_nonneg _ _ _ _))
  have b₁ := (zeroth_ceiling r obs.regular m₀ i).trans
    (mul_le_mul_of_nonneg_right area (powerCap_nonneg _ _ _))
  have b₂ := mul_le_mul_of_nonneg_left (observed_exposure h f obs v₀ n a area)
    (inv_nonneg.mpr (Real.sqrt_nonneg t))
  refine (m.trans (add_le_add b₀ (add_le_add b₁ b₂))).trans_eq ?_
  rw [exposure_div,combinedPrice,areaPrice]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Rapid
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
