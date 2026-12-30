/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariablePrices

/-! # Bounding the changing-field terms by area -/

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

theorem motionDensity_nonneg (k : Collar B) (i : Fin 4) (l : 0 < ℓ)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (w : 0 < ρ) {α : ℝ} (q : 0 ≤ α) (M : ℝ) :
    0 ≤ motionDensity k ℓ i L V ρ α M L := by
  have b₀ : 0 ≤ baseline k ℓ i L V ρ :=
    mul_nonneg (by positivity) (geometric_nonneg k i l p d₀ w)
  have b₁ : 0 ≤ angular k ℓ i ρ := by
    have := gain_nonneg k ℓ i
    unfold angular
    positivity
  have b₂ : 0 ≤ variance k ℓ i ρ := by unfold variance; positivity
  exact add_nonneg (add_nonneg (mul_nonneg b₀ (powerCap_nonneg M L 0))
    (mul_nonneg b₁ (mul_nonneg q (powerCap_nonneg M L 2))))
      (mul_nonneg b₂ (mul_nonneg q (powerCap_nonneg M L 1)))

theorem changing_mono (b : Family J x (Spatial.chargeUnit ε) M 10)
    (k : Collar B) (i : Fin 4) (l : 0 < ℓ)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (w : 0 < ρ) {α : ℝ} (q : 0 ≤ α)
    (N Q η ζ ξ : ℝ) :
    Monotone (changing b k ℓ i L V ρ α N Q η ζ ξ) := by
  intro a b₀ hab
  have v : 0 ≤ phaseCap b.P b.N L := by
    unfold MeteredRun.phaseCap
    exact mul_nonneg measureReal_nonneg b.box
  have h := k.nonnegA
  refine add_le_add (mul_le_mul_of_nonneg_right hab (entryCap_nonneg _ _ _ _)) <|
    add_le_add (mul_le_mul_of_nonneg_right hab (motionDensity_nonneg k i l p d₀ w q _)) ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hab (powerCap_nonneg _ _ _)) (by positivity))) (by positivity)

theorem launch_area (h : ExactFields r K) (reg : Cuts.Regular D)
    (n : Window k i (SI.light*Λ) P ρ)
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G)
    (area : volume.real (shell k (SI.light*Λ) ρ ∩ D) ≤ (SI.light*Λ)^2 * H) :
    launchCost r k D ρ (H * initialPrice ε K G) := by
  have m := launch_calibrated h reg n a
  have l := mul_pos light_pos d.length
  refine ⟨m.1,m.2.trans (div_le_div_of_nonneg_right ?_ l.le)⟩
  exact (div_le_iff₀ (pow_pos l 2)).mpr ((mul_le_mul_of_nonneg_right area
    (show 0 ≤ initialPrice ε K G from sq_nonneg _)).trans_eq (by ring))

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
