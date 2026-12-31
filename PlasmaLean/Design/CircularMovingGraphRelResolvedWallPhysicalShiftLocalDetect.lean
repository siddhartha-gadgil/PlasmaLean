/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalMass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalCost

/-! # A lower bound for first visits or macroscopic excursions -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

theorem Local.detect (j : Local U (gas b W Λ)) (c₀ : Charged.Controlled d L hi)
    (h : Chamber d L hi) (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W)
    (i : Fin 4) (k : 0 ≤ K) :
    ∃ t > (0 : ℝ), ∃ H > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ≤ α i) →
    α i.castSucc.castSucc = 1 / η ^ 2 →
    ∀ (r : Physical d L hi α K), Cuts.Regular (domain b.R Λ) →
    ∀ {P : Measure Book}, Process (domain b.R Λ) r.system i P →
      t * η ≤ arrivals P U + P.real (excursion j.σ) := by
  obtain ⟨n,np,a,ap,H,hp,m⟩ := j.mass c₀ h cover f mw i
  obtain ⟨b₁,p,w⟩ := j.cost b h.room.le
  obtain ⟨B,der⟩ := derivatives j.smooth j.compact j.cut j.support
  obtain ⟨C,R,co⟩ := curvature
  have e : 1 ≤ priceCap i L (capForce ε K i) B := (le_max_left ..).trans (le_max_left ..)
  have pl := Physical.positive_cap b h.room.le
  have pf := floor_positive i pl np
  obtain ⟨s,sp,t,tp,sc⟩ := scaled co e pf ap p
  refine ⟨t,tp,H / s,div_pos hp sp,?_⟩
  filter_upwards [(shrink sp).eventually m, (shrink sp).eventually w,
    eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (lt_min sp zero_lt_one))] with η obs cost pos small
  change 0 < η at pos
  obtain ⟨me,ml⟩ := lt_min_iff.mp small
  obtain ⟨T,mt,band,z⟩ := obs
  intro α v g u r o P q
  have high : 1 ≤ α i.castSucc.castSucc := by
    rw [u, le_div_iff₀ (sq_pos_of_pos pos),one_mul]
    exact pow_le_one₀ pos.le ml.le
  have bd := der.ready j.range (r.frequency i) high pl (capForce_nonneg ε k i)
    (r.occupied_support o i) (ae_of_all _ (r.force_bound i)) np band
  have re : (α i.castSucc.castSucc)⁻¹ = η ^ 2 := by rw [u,one_div,inv_inv]
  rw [re] at bd
  refine sc _ pos _ _ _ (z α v ?_ r o) (cost r o q)
    (Touch.force bd bd.neg j.near o q mt co (sq_pos_of_pos pos) ?_ pf)
  · exact fun i h => by simpa only [div_div_eq_mul_div,div_div] using g i h
  rw [sq]
  exact mul_le_mul_of_nonneg_right me.le pos.le

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
