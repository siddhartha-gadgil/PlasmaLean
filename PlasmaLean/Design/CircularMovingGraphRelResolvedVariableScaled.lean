/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableScale

/-! # Count bound for a moving-field strip at fixed physical width -/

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

theorem moving_scaled (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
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
  exact (moving_ceiling h t s c u obs g p d₀ v₀ n q a j).trans
    (((changing_mono b k i l p d₀ n.1 q N Q η ζ ξ) area).trans_eq
      (changing_scale b k i l p₀ _ _ _ _ _ _ _ _ _))

/-- Neither the mark nor its collar needs to lie in a protected region.
Only the denominator is taken there. This ratio counts every reaching
history, including those born after time zero. -/
theorem moving_relative (h : Measured r y K C) (t : r.Bulk η ζ Θ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (v₀ : Speed (position j) L V)
    (p₀ : 0 < a₀) (cover : L / |Collar.coupling (position j)| * k.A ≤ a₀)
    (small : 10*a₀ < k.δ * (SI.light*Λ)) (thin : 6*a₀ ≤ SI.light*Λ)
    (q : 0 ≤ α (position j).castSucc.castSucc) (birth : BirthBound b L N Q)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u)
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    R.real (reaching U (SI.light*Λ)) /
        R.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) ≤
      (driftPrice k (position j) L V a₀ (b.P.A+10*b.N) (3*a₀*H₀) / (SI.light*Λ)^2 +
        dynamicPrice b k (position j) L V a₀ (α (position j).castSucc.castSucc)
          N Q η ζ (3*a₀*H₀ * initialPrice ε K G) (3*a₀*H₀) / (SI.light*Λ)) /
        Gross.initial T j := by
  have l := mul_pos light_pos d.length
  have n := physical_window k (position j) l p₀ cover small
  have area := shell_area k l p₀ c price thin D
  have launch := launch_area h.fields obs.regular n a area
  exact fraction_le h.preserved obs g me vol sh
    (moving_scaled h.fields t s c u obs g p d₀ v₀ p₀ n q birth launch area)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
