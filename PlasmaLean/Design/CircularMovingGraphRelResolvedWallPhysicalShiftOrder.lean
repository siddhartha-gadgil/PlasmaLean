/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftSingle

/-! # Sharp first visitation rate for a regular interior surface -/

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

/-- Upper bound at the inverse square root of the observed angular rate. -/
theorem upper (d : Loaded b W S w Λ) (a : b.Q ≤ L) (k : 0 ≤ K)
    (i : Fin 4) (l : Skin.Linear U) :
    ∃ C > (0:ℝ), ∀ η > (0:ℝ), ∀ {α : Fin 6 → ℝ} (r : Physical d L hi α K),
    1 / η ^ 2 ≤ α i.castSucc.castSucc → ∀ {D : Set Space},
    Cuts.Regular D → ∀ {P E : Measure Book}, Process D r.system i P →
    Process D r.system 2 E → arrivals P U ≤ C * η := by
  obtain ⟨δ,p,A,_,z⟩ := tube_of_linear l
  obtain ⟨s,v,j⟩ := single b a k i p
  let C := 6 * densityPrice b S w Λ L δ A * s
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro η u α r h D o P E q e
  have := q.finite
  refine (WallDiffusion.inside (mul_pos v u) p le_rfl (j _ u r h o q) (tight r o q e p z)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) u.le

/-- The lower bound uses only rates of order the square root of the
observed rate for the other charged species. The neutron is unrestricted. -/
theorem Local.lower_visits (j : Local U (gas b W Λ)) (c₀ : Charged.Controlled d L hi)
    (h : Chamber d L hi) (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W)
    (i : Fin 4) (k : 0 ≤ K) :
    ∃ t > (0 : ℝ), ∃ H > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ≤ α i) →
    α i.castSucc.castSucc = 1 / η ^ 2 →
    ∀ (r : Physical d L hi α K), Cuts.Regular (domain b.R Λ) →
    ∀ {P E : Measure Book}, Process (domain b.R Λ) r.system i P →
    Process (domain b.R Λ) r.system 2 E → t * η ≤ arrivals P U := by
  obtain ⟨t,tp,H,hp,v⟩ := j.detect c₀ h cover f mw i k
  obtain ⟨s,sp,z⟩ := single b h.room.le k i (half_pos j.positive)
  let c := |entries b S w Λ i| + 1
  have cp : 0 < c := by unfold c; positivity
  refine ⟨t / 2,half_pos tp,H,hp,?_⟩
  have m := lt_min (show 0 < 1 / s by positivity)
    (show 0 < t / 2 / (c * (3 * s ^ 2)) by positivity)
  filter_upwards [v,eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds m)] with η u p g
  change 0 < η at p
  obtain ⟨a,w₀⟩ := lt_min_iff.mp g
  intro α q b' e r o P E l t₀
  have k₀ := u α q b' e r o l
  have se := coarse (mul_pos sp p) ((lt_div_iff₀' sp).mp a).le (z η p r e.ge o l)
  have pc : P.real univ ≤ c := by
    rw [l.mass]
    exact (r.incoming_le o t₀ i).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have step := se.trans (mul_le_mul_of_nonneg_right pc (by positivity))
  have small := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀' (by positivity : 0 < c * (3 * s ^ 2))).mp w₀).le p.le
  linarith only [k₀,step,small]

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
