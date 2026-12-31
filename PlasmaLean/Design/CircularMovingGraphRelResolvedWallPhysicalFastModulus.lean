/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedFrequency

/-! # Explicit conversion of approximation and derivative bounds to a power law -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

/-- A first-order family of radial trials. The L² derivative loss is at
most n powers of the approximation scale. The bound on the momentum
support can be chosen independently of that scale. -/
def Modulus (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (n : ℕ) : Prop :=
  ∀ C : ℝ, ∃ A ≥ (1:ℝ), ∃ P : ℝ, ∀ η ∈ Ioc (0:ℝ) 1,
    ∃ χ, LocalError d L hi (η*A) χ ∧
      Diffusive.DragPrice χ (Spatial.chargeUnit ε) C 10 (A/η^n) P

namespace Charged

/-- At fixed device, a bounded first derivative gives error of order
α^(-1/2) and losing one derivative gives error of order α^(-1/4).
For each radius η, the conclusion starts at time η^(n+1) seconds. -/
theorem Controlled.modulus (f : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) {n : ℕ} (m : Modulus d L hi n) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η^(2*(n+1)) ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (η^(n+1)) (10:ℝ),
      ∃ F : Species.Phase → ℝ,
      Bound ((Mild.marked slots).indicator (F - ⇑(Y t))) (η*B) ∧
      ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨C,H,p,D,d₀,B,q,g⟩ := f.frequency h y
  obtain ⟨A,u,P,k⟩ := m C
  have dp := zero_lt_one.trans_le d₀
  have ap := zero_lt_one.trans_le u
  let R := max b.Rₘ P
  let Y₀ := max H (D^2 * R^3)
  refine ⟨Y₀,lt_max_of_lt_left p,A*B,by positivity,?_⟩
  intro η l α v₁ w K r t ht
  obtain ⟨χ,j,e⟩ := k η l
  let s := η^(n+1) / D
  have y₀ : 0 < η := l.1
  have sp : 0 < s := by unfold s; positivity
  have sl : s ≤ η^(n+1) := div_le_self (by positivity) d₀
  have sd : s*D ≤ 1 := by
    rw [show s*D = η^(n+1) from div_mul_cancel₀ _ dp.ne']
    exact pow_le_one₀ y₀.le l.2
  have se : s ≤ η*A :=
    (sl.trans (pow_le_of_le_one y₀.le l.2 (Nat.succ_ne_zero _))).trans
      (le_mul_of_one_le_right y₀.le u)
  have sa : s*(A/η^n) ≤ η*A := by
    refine (mul_le_mul_of_nonneg_right sl (by positivity : 0 ≤ A/η^n)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  have a : ∀ i, i ≠ 5 → max H ((s^2)⁻¹ * R^3) ≤ α i := by
    intro i l₀
    refine le_trans ?_ (w i l₀)
    rw [Nat.mul_comm 2,pow_mul]
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans <| le_div_self (p.le.trans (le_max_left ..))
        (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ y₀.le l.2))
    rw [show (s^2)⁻¹ * R^3 = (D^2 * R^3) / (η^(n+1))^2 by
      unfold s; field_simp]
    exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
  rw [← mul_assoc]
  exact g sp sd se sa j e α v₁ a r t ⟨sl.trans ht.1,ht.2⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
