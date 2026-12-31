/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedEquation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedLift

/-! # Exact charged subsystem of each regularized Maxwell pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Charged
open MaxwellGroup Discrepancy.Comparison Discrepancy.Exterior
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {r r' : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (r i)} {h' : ∀ i, Measurable (r' i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η s : ℝ}

theorem erase_truncated (u : Truncated L x₀) : Truncated L (erase x₀) := by
  filter_upwards [erase_eq x₀,u] with z c h k
  rw [c,h k,ite_self]

theorem erase_box (b : Box M x₀) (n : 0 ≤ M) : Box M (erase x₀) :=
  Capped.mask_box (S:=slots) (Eventually.mono b fun _ i _ => i) n

theorem erase_fuel (b : Capped fuels M x₀) : Capped fuels M (erase x₀) := by
  filter_upwards [b,erase_eq x₀] with z j e k
  rw [e,ite_eq_right (live_fuel k)]
  exact j k

theorem erase_emission (n : q 5 = 0) (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (T : ℝ) (c : Continuous f) :
    emission m q pm T (erase.continuous.comp c) = emission m q pm T c := by
  apply ContinuousMap.ext
  intro t
  exact current_eq n (f t) m pm

/-- For any replacement of the neutron collision frequency, dropping
neutron births exactly projects the same pulse and preserves both
Maxwell fields. No smallness estimate is involved in this step. -/
theorem Independent.pulse (d : Independent G) (n : q 5 = 0)
    (h' : ∀ i, Measurable (r' i)) (w : ∀ i, i ≠ 5 → r i = r' i)
    (g : Pulse a h m pm κ p D δ R x₀ u₀ u f) :
    Pulse (projected a n) h' m pm κ p D δ R (erase x₀) u₀ u (fun t => erase (f t)) := by
  have e := d.equation (projected a n) h' w g
  refine ⟨⟨e,?_,fun t ht => erase_box (g.evolution.box _ ht) (a.safe.pos t ht.1).le⟩,
    fun t ht => erase_fuel (g.fuel t ht),?_,?_⟩
  · have b : emission m q pm T e.cont = emission m q pm T g.evolution.equation.cont :=
      erase_emission n m pm T g.evolution.equation.cont
    rw [b]
    exact g.evolution.field
  · intro t ht
    refine ⟨?_,erase_truncated (g.location t ht).2⟩
    filter_upwards [erase_eq (f t),(g.location t ht).1] with z u i k
    rw [u,i k,ite_self]
  intro t φ ψ b₁ b₂
  rw [charge_eq n]
  exact g.constraints _ _ _ b₁ b₂

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
