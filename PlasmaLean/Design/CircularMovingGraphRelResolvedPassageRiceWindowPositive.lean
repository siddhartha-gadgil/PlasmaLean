/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowTime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositiveFlow

/-! # Nonnegative even response and a lower bound on transverse velocities -/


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

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}

theorem displayed_nonneg (l : 0 < ℓ) (ht : Scale t Δ) {f : ℝ → ℝ}
    (p : ∀ z, 0 ≤ deriv f z)
    (c : ∀ z, deriv f z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (frequencyAt ℓ t Δ * z))
    (r₀ : Patch k U) (i : Fin 4) (s : Gross.Tree.Kinetic.State) :
    0 ≤ displayed r₀ i ℓ t Δ f s := by
  let z := ℓ⁻¹ • s.2.1
  let g := r₀.m.localize k.h
  by_cases e : deriv f (g z) = 0
  · simp [displayed,g,z] at e ⊢
    rw [e]
    simp
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (r₀.range z).1 (p (g z)))
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (c (g z) e))) (velocity_nonneg _ _ _ ht.strength))
    (mul_nonneg l.le ht.positive.le)

theorem displayed_floor (r₀ : Patch k U) (i : Fin 4) (s : Gross.Tree.Kinetic.State)
    (l : 0 < ℓ) (ht : Scale t Δ) {f : ℝ → ℝ}
    (p : ∀ z, 0 ≤ deriv f z)
    (c : ∀ z, deriv f z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (frequencyAt ℓ t Δ * z))
    {C : ℝ} (q : 0 ≤ C)
    (o : r₀.η (ℓ⁻¹ • s.2.1) = 1)
    (j : let m := Rapid.normal r₀.m (ℓ⁻¹ • s.2.1)
         C ≤ t * Rapid.weight i t s.2.2 * ⟪s.2.2,m⟫ * ⟪SI.speed i s.2.2,m⟫) :
    C / (2*order t Δ) / ℓ * deriv f (r₀.m.localize k.h (ℓ⁻¹ • s.2.1)) ≤
      displayed r₀ i ℓ t Δ f s := by
  let g := r₀.m.localize k.h (ℓ⁻¹ • s.2.1)
  by_cases e : deriv f g = 0
  · change _ * deriv f g ≤ _
    rw [e,mul_zero]
    exact displayed_nonneg l ht p c _ _ _
  have m := c _ e
  have d : 0 ≤ deriv f g := p _
  dsimp only [displayed]
  rw [o,one_mul]
  calc
    _ = deriv f g * ((1:ℝ)/2) * C / (ℓ*order t Δ) := by unfold g; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left m d) j q
        (mul_nonneg d ((by norm_num : (0:ℝ) ≤ 1/2).trans m)))
          (mul_nonneg l.le ht.positive.le)

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
