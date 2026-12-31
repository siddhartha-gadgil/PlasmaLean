/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningLayer

/-! # Uniform composite asymptotics through launch -/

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


/-- A single strong asymptotic formula on the entire phase space and
closed pulse interval. The localized angular transient is retained. -/
theorem Charged.Controlled.composite (f : Charged.Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ F : Species.Phase → ℝ,
        Bound ((Mild.marked Charged.slots).indicator
          ((F - ⇑(Y t)) - (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
            radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))) η ∧
        ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨s,p,g⟩ := h.opening_window y e
  obtain ⟨H,j,o⟩ := f.strong y p (half_pos e)
  obtain ⟨U,_,l⟩ := Charged.layer_decay d p.1 (half_pos e)
  refine ⟨max H U,lt_max_of_lt_left j,?_⟩
  intro α a b K r t ht
  rcases le_total t s with i|i
  · obtain ⟨F,q,u⟩ := g α a r t ⟨ht.1,i⟩
    exact ⟨F,Charged.bound q,u⟩
  obtain ⟨F,q,u⟩ := o α a (fun i h => (le_max_left ..).trans (b i h)) r t ⟨i,ht.2⟩
  have k := q.sub (l α (fun i h => (le_max_right ..).trans (b i h)) t i)
  rw [← Charged.cut_sub,add_halves] at k
  exact ⟨F,k,u⟩

/-- When neutrons also scatter rapidly, the same approximation in
global phase L² holds simultaneously for the full six-slot density. -/
theorem Chamber.composite (h : Chamber d L hi) (y : Isotropic d L hi Y) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10,
      ∃ F : Species.Phase → ℝ,
        Bound ((F - ⇑(Y t)) - (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
          radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))) η ∧
        ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨s,p,g⟩ := h.opening_window y e
  obtain ⟨U,l⟩ := eventually_atTop.1 (spin_strong d.profile.data (half_pos e) one_pos)
  filter_upwards [h.controlled.strong y p (half_pos e),eventually_ge_atTop (0 : Fin 6 → ℝ),
    eventually_ge_atTop (fun i => U i / s)] with α o a b K r t ht
  rcases le_total t s with i|i
  · exact g α a r t ⟨ht.1,i⟩
  obtain ⟨F,q,u⟩ := o r t ⟨i,ht.2⟩
  have z : U ≤ fun i => α i*t := fun j =>
    ((div_le_iff₀ p.1).mp (b j)).trans (mul_le_mul_of_nonneg_left i (a j))
  have w : spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i => α i*t) 1 =
      spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t := by
    funext z
    unfold spin Angular.angular limitTrace Angular.evolve
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    congr 2
    ring
  have k := q.sub (l _ z)
  rw [w,add_halves] at k
  exact ⟨F,k,u⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
