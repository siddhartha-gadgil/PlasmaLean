/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceFlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSupport

/-! # Spatial Lipschitz estimate for the prepared isotropic seed -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}

def sectionSeed (_d : Loaded b W S w Λ) (z : Space) (y : Species.Momentum) :=
  radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,y)

theorem pointwise_price (R : ℝ) {B : ℝ} (k : 0 ≤ B)
    {Z : Space → Species.Momentum → ℝ} (q : ∀ z, Continuous (Z z))
    (j : ∀ z z' y, ‖Z z y - Z z' y‖ ≤ B * dist z z')
    (c : ∀ z y, Z z y ≠ 0 → ‖y.2‖ ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ z z' : Space,
      eLpNorm (Z z - Z z') 2 Species.μ ≤ ENNReal.ofReal (C * dist z z') := by
  let A := allSlots R
  have e : MeasurableSet A := MeasurableSet.univ.prod measurableSet_closedBall
  let D := Species.μ A ^ (1 / (2:ℝ≥0∞).toReal)
  have f : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (allSlots_finite _)
  refine ⟨D.toReal * B,by positivity,?_⟩
  intro z z'
  have w : eLpNorm (A.indicator (fun _ => B * dist z z')) 2 Species.μ =
      ENNReal.ofReal (D.toReal * B * dist z z') := by
    rw [eLpNorm_indicator_const e.nullMeasurableSet (by norm_num) (by norm_num),
      Real.eNorm_eq_ofReal_abs,abs_of_nonneg (by positivity),mul_assoc,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal f,mul_comm]
  rw [← w]
  refine eLpNorm_mono ((q z).sub (q z')).aestronglyMeasurable ?_
  intro y
  by_cases m : y ∈ A
  · rw [indicator_of_mem m,Real.norm_of_nonneg (mul_nonneg k dist_nonneg)]
    exact j z z' y
  have v (a) : Z a y = 0 := by
    by_contra n
    exact m ⟨mem_univ _,mem_closedBall_zero_iff.mpr (c a y n)⟩
  rw [Pi.sub_apply,v,v,sub_self,norm_zero]
  exact norm_nonneg _

theorem seed_price (d : Loaded b W S w Λ) : ∃ C ≥ (0 : ℝ), ∀ z z' : Space,
    eLpNorm (sectionSeed d z - sectionSeed d z') 2 Species.μ ≤
      ENNReal.ofReal (C * dist z z') := by
  choose C h using piece_lipschitz d.profile.data .scalar
  let B := ∑ i, (C i : ℝ)
  have k : 0 ≤ B := Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)
  refine pointwise_price b.Rₘ k (Z:=sectionSeed d) ?_ ?_ ?_
  · intro x
    obtain ⟨s,m,_⟩ := radial_seed d.profile.data x
    exact (show s.val = sectionSeed d x from funext m) ▸ s.cont
  · intro z z' y
    rw [← dist_eq_norm]
    have g := (h y.1).dist_le_mul (z,y.2) (z',y.2)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at g
    exact g.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f:=fun i => (C i : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ _)) dist_nonneg)
  obtain ⟨_,_,u⟩ := piece_ball d.profile.data
  exact fun z y n => (u .scalar y.1 z y.2 n).2

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
