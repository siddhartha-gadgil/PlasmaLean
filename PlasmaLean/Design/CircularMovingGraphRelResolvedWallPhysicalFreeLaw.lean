/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeObserve

/-! # The Brownian laws and chamber bound at fixed geometry -/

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

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

namespace Physical
variable (r : Physical d L hi α K)

theorem vacant (t : ℝ) {a : Space}
    (ha : a ∉ closedBall (0:Space) (radius b.R Λ)) : r.system.Vacant t a := by
  apply Operation.vacant r.thermal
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
theorem enclosed (i : Fin 4) :
    Gross.Windows.Enclosed (domain b.R Λ) r.system i := by
  have := light_pos
  refine ⟨⟨0,mem_ball_self (by unfold radius; positivity)⟩,?_⟩
  intro f
  refine ⟨closedBall 0 (radius b.R Λ),regular _ _,subset_univ _,isCompact_closedBall _ _,
    closedBall_subset_ball (lt_add_one _),?_⟩
  exact fun t _ => ae_of_all _ fun _ h => Gross.Windows.vacuous (r.vacant t h) i f

/-- A Brownian path realization of each species of the free evolution,
before choosing a target set. This result does not impose absorbing or
reflecting dynamics on a material wall. -/
theorem law (i : Fin 4) (p : 0 ≤ α i.castSucc.castSucc) :
    ∃ X B, WeakSDE (domain b.R Λ) r.system i X B := by
  obtain ⟨_,e⟩ := Gross.Tree.kinetic_balance (r.enclosed i)
  have a (q : Space) : r.system.ν i ‖q‖ = α i.castSucc.castSucc / ‖q‖^3 := by
    simp only [r.rate_eq]
  have n (q : Space) : 0 ≤ r.system.ν i ‖q‖ := by rw [a]; positivity
  obtain ⟨_,_,l⟩ := dense_ledger (regular _ _) e n
  have m : Measurable (frequency r.system i) := by
    unfold frequency
    simp only [a]
    fun_prop
  obtain ⟨_,t⟩ := l.tangential_driver p a
  obtain ⟨_,j⟩ := t.driven (l.represented e m n)
  exact ⟨_,_,j.weak_sde⟩

theorem density_law (i : Fin 4) (t : ℝ) (a : Space) :
    SI.phase (r.system.u i) t a ≤ Magnetic.ceilingLaw (b.P.A+10*b.N) L :=
  Magnetic.ceiling_measure (u:=r.cells t (SI.light⁻¹ • a)) (r.thermal.density i t a)
    (Filter.Eventually.mono (r.traces.box t _) fun _ h => h.2) (r.traces.support t _)

theorem occupied_support (a : Cuts.Regular D) (i : Fin 4) :
    ∀ᵐ z ∂occupied D r.system i 0 10, ‖z.2.2‖ ≤ L := by
  let A := {z : Gross.Tree.Kinetic.State | L < ‖z.2.2‖}
  have m : MeasurableSet A := measurableSet_lt measurable_const measurable_snd.snd.norm
  suffices occupied D r.system i 0 10 A = 0 by
    simpa only [ae_iff,not_le] using this
  rw [← lintegral_indicator_one m, Renewal.full_occupation a _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards with t
  rw [Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards with x
  refine nonpos_iff_eq_zero.mp ((lintegral_mono' (r.density_law i t x) le_rfl).trans ?_)
  rw [Magnetic.ceilingLaw,lintegral_smul_measure]
  have h : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      A.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞) (t,x,p) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact indicator_of_notMem (not_lt_of_ge (mem_closedBall_zero_iff.mp hp)) _
  rw [lintegral_congr_ae h]
  simp

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
