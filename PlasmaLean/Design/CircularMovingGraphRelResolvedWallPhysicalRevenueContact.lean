/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnContact

/-! # A common threshold for the five charged species -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit

theorem contact (g : Chamber d L hi)
    {δ l : ℝ} (p : 0 < δ) (a : 1 ≤ l) (m : 240 * WallBirth.bound b.P ≤ l) :
    ∃ K ≥ (0 : ℝ), ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      (∀ i, i ≠ 5 → H ≤ α i) → ∃ r : Physical d L hi α K, Contact r δ l := by
  obtain ⟨H,h,K,k,o⟩ := g.laws
  let C := fun i : Fin 4 => WallDiffusion.expPrice i L δ (capForce ε K i) l
  refine ⟨K,k,max H (∑ i, |C i|),h.trans_le (le_max_left ..),?_⟩
  intro α n j
  obtain ⟨r,Q,i⟩ := o α n (fun i b => (le_max_left ..).trans (j i (by
    intro y
    subst i
    exact b rfl)))
  have f : Guard ε K L δ l α := by
    intro z
    have u : C z ≤ ∑ i, |C i| := (le_abs_self _).trans
      (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ z))
    exact u.trans ((le_max_right ..).trans (j z.castSucc.castSucc (by fin_cases z <;> norm_num)))
  have q : ∀ j, Process (domain b.R Λ) r.system j (Q j) :=
    fun j => (i j).choose_spec.toProcess
  exact ⟨r,Q,i,fun _ s => ⟨r.exp_visits g.room.le (regular ..) q k a m f p s,
    fun c => r.exp_joules g.room.le (regular ..) q k a m f p c s⟩⟩


end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
