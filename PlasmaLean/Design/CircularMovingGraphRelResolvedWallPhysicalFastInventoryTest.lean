/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryUniform

/-! # Weighted inventory of one species in a closed momentum ball -/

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


namespace Inventory

/-- Isolate one slot and restrict only outside the occupied momentum ball. -/
def test (L : ℝ) (i : Fin 6) (g : Space → ℝ) :=
  (({i} : Set (Fin 6)) ×ˢ closedBall (0:Space) L).indicator
    (fun y : Species.Momentum => g y.2)

theorem test_radial {g : Space → ℝ} (a : Invariant g) (L : ℝ) (i : Fin 6) :
    Radial (test L i g) := by
  intro j p q e
  simp only [test,Set.indicator,mem_prod,mem_closedBall_zero_iff,e,a p q e]

theorem test_zero {i : Fin 6} (a : i ≠ 5) (L : ℝ) (g : Space → ℝ) (q : Space) :
    test L i g (5,q) = 0 := by
  apply indicator_of_notMem
  exact fun j => a (mem_singleton_iff.mp j.1).symm

theorem test_mem {g : Space → ℝ} (c : Continuous g) (L : ℝ) (i : Fin 6) :
    MemLp (test L i g) 2 Species.μ := by
  let A := ({i} : Set (Fin 6)) ×ˢ closedBall (0:Space) L
  have k : IsCompact A := isCompact_singleton.prod (isCompact_closedBall ..)
  have h := c.comp (continuous_snd (X:=Fin 6))
  obtain ⟨C,q⟩ := k.exists_bound_of_continuousOn h.continuousOn
  refine (memLp_indicator_const (μ:=Species.μ) 2 k.measurableSet.nullMeasurableSet C
    (.inr k.measure_lt_top.ne)).mono'
      (h.measurable.indicator k.measurableSet).aestronglyMeasurable ?_
  filter_upwards with x
  unfold test
  by_cases e : x ∈ A
  · rw [indicator_of_mem e,indicator_of_mem e]; exact q _ e
  rw [indicator_of_notMem e,indicator_of_notMem e,norm_zero]

theorem read_test {g : Space → ℝ} (c : Continuous g) (i : Fin 6)
    {f : Species.Momentum → ℝ} (m : MemLp f 2 Species.μ)
    (off : ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall (0:Space) L → f p = 0) :
    (∫ p, f p * test L i g p ∂Species.μ) = ∫ p, f (i,p) * g p := by
  have e : Integrable (fun p => f p * test L i g p) Species.μ :=
    m.integrable_mul (test_mem c L i)
  rw [integral_prod _ e,integral_count,Finset.sum_eq_single i]
  · apply integral_congr_ae
    filter_upwards [species_ae off i] with p h
    by_cases b : p ∈ closedBall (0:Space) L
    · simp only [test,indicator,mem_prod,mem_singleton_iff,b,and_self,ite_true]
    rw [h b,zero_mul,zero_mul]
  · intro j _ n
    simp [test,Set.indicator,n]
  simp

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
