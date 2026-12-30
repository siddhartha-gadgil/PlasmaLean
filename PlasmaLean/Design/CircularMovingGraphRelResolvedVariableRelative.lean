/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCount

/-! # Changing-field fractions for a located interface -/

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
variable {Z : Measure Book}

theorem relative (h : Measured r y K C) (t : r.Bulk η ζ Θ)
    (s : Located k O U H₀)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (f : Gross.Tree.Kinetic.Process D r.system (position j) Z)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (v₀ : Speed i L V)
    (p₀ : 0 < a₀) (cover : L / |Collar.coupling i| * k.A ≤ a₀)
    (small : 10*a₀ < k.δ * (SI.light*Λ)) (thin : 6*a₀ ≤ SI.light*Λ)
    (q : 0 ≤ α i.castSucc.castSucc) (birth : BirthBound b L N Q)
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    R.real (reaching U (SI.light*Λ)) /
        Z.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) ≤
      (driftPrice k i L V a₀ (b.P.A+10*b.N) (3*a₀*H₀) / (SI.light*Λ)^2 +
        dynamicPrice b k i L V a₀ (α i.castSucc.castSucc)
          N Q η ζ (3*a₀*H₀ * initialPrice ε K G) (3*a₀*H₀) / (SI.light*Λ)) /
        Gross.initial T j := by
  have l := mul_pos light_pos d.length
  have n := physical_window k i l p₀ cover small
  have area := shell_area k l p₀ s.compact s.strips thin D
  have launch := launch_area h.fields obs.regular n a area
  have z := Gross.initial_pos vol j
  have m := count h.fields t s.regular s.compact s.cover obs g p d₀ v₀ p₀ n q birth launch area
  rw [resident_mass h.preserved obs f me vol sh]
  refine (div_le_div_of_nonneg_right m (mul_pos (pow_pos l 3) z).le).trans_eq ?_
  field_simp

theorem uniform (b : Family J x (Spatial.chargeUnit ε) M 10)
    (K η ζ : ℝ) (s : Located k O U H₀)
    (p : 0 ≤ L) (me : MeasurableSet T) (vol : 0 < volume.real T)
    (q : 0 ≤ α i.castSucc.castSucc) :
    ∃ X Y : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {W S w A D}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R Z : Measure Book} {C Θ : ℝ},
      Measured r y K C → r.Bulk η ζ Θ →
      ObservationDomain v W w Λ A D → Gross.Tree.Kinetic.Process D r.system i R →
      Gross.Tree.Kinetic.Process D r.system (position j) Z → expand Λ T ⊆ shieldInner v W w Λ →
      R.real (reaching U (SI.light*Λ)) / Z.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) ≤
        ((X/(SI.light*Λ)^2 + Y/(SI.light*Λ)) / Gross.initial T j) := by
  obtain ⟨N,Q,birth⟩ := birth_bound b L
  obtain ⟨G,_,a⟩ := reference_bound k s.compact
  let a₀ := max 1 (L / |Collar.coupling i| * k.A)
  have pos : 0 < a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cov : L / |Collar.coupling i| * k.A ≤ a₀ := le_max_right _ _
  let H := 3*a₀*H₀
  refine ⟨driftPrice k i L SI.light a₀ (b.P.A+10*b.N) H,
    dynamicPrice b k i L SI.light a₀ (α i.castSucc.castSucc)
      N Q η ζ (H * initialPrice ε K G) H,?_⟩
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [l.eventually (eventually_ge_atTop (6*a₀)),
    (l.const_mul_atTop k.positive).eventually (eventually_gt_atTop (10*a₀))]
    with Λ thin small W S w A D d r R Z C Θ h t obs g f sh
  exact (relative h t s obs g f p light_pos.le (Speed.light _ _) pos cov small thin
      q birth a me vol sh)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
