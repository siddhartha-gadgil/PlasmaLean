/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalGlobal
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord

/-! # Thermal path laws on an auxiliary domain outside the entire free pulse -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Radius in metres covering every active phase point of the free
evolution. It is an observation radius, independent of the wall. -/
def radius (R Λ : ℝ) := SI.light * |Λ*R+10|

/-- A bounded path observation region with a one-metre buffer beyond
the support bound of the whole free evolution. -/
def domain (R Λ : ℝ) := ball (0:Space) (radius R Λ + 1)

/-- The auxiliary observation region is regular at every length. -/
theorem regular (R Λ : ℝ) : Cuts.Regular (domain R Λ) := by
  have := light_pos
  exact regular_ball _ (by unfold radius; positivity)

variable {r : Measurement d} {s : SI.System univ}

/-- At every time the global system has vacuum outside a bounded ball.
This is the support statement of the kinetic equation in all of space. -/
theorem Global.vacant (g : Global r s) (t : ℝ) {a : Space}
    (ha : a ∉ closedBall (0:Space) (radius b.R Λ)) : s.Vacant t a := by
  apply Operation.vacant g.thermal
  apply r.traces.spatial
  intro p
  have h := mem_closedBall_zero_iff.mp p
  apply ha
  rw [mem_closedBall_zero_iff,radius]
  have k := mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) light_pos.le
  change SI.light * ‖SI.light⁻¹ • a‖ ≤ _ at k
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr light_pos),
    ← mul_assoc,mul_inv_cancel₀ light_pos.ne',one_mul] at k

/-- Compact support within the auxiliary region for every momentum
test, including those with nonzero angular dependence. -/
theorem Global.enclosed (g : Global r s) (i : Fin 4) :
    Gross.Windows.Enclosed (domain b.R Λ) s i := by
  have := light_pos
  refine ⟨⟨0,mem_ball_self (by unfold radius; positivity)⟩,?_⟩
  intro f
  refine ⟨closedBall 0 (radius b.R Λ),regular _ _,subset_univ _,isCompact_closedBall _ _,
    closedBall_subset_ball (lt_add_one _),?_⟩
  exact fun t _ => ae_of_all _ fun _ h => Gross.Windows.vacuous (g.vacant t h) i f

/-- A Brownian path realization of each species of the free evolution,
before choosing a target set. This result does not impose absorbing or
reflecting dynamics on a material wall. -/
theorem Global.law (g : Global r s) (i : Fin 4) (p : 0 ≤ α i.castSucc.castSucc) :
    ∃ X B, WeakSDE (domain b.R Λ) s i X B := by
  obtain ⟨_,e⟩ := Gross.Tree.kinetic_balance (g.enclosed i)
  have a (q : Space) : s.ν i ‖q‖ = α i.castSucc.castSucc / ‖q‖^3 := by
    simp only [g.rate_eq]
  have n (q : Space) : 0 ≤ s.ν i ‖q‖ := by rw [a]; positivity
  obtain ⟨_,_,l⟩ := dense_ledger (regular _ _) e n
  have m : Measurable (frequency s i) := by
    unfold frequency
    simp only [a]
    fun_prop
  obtain ⟨_,t⟩ := l.tangential_driver p a
  obtain ⟨_,j⟩ := t.driven (l.represented e m n)
  exact ⟨_,_,j.weak_sde⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
