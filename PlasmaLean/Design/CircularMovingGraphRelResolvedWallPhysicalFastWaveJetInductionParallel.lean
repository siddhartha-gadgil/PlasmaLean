/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionEndpoint

/-! # Strict interaction of two dipole currents at the same spatial points -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

variable {V X₁ X₂ : MaxwellGroup.State}

theorem forward_add (a : Forward V X₁) (b : Along V X₂) :
    Forward V (X₁ + X₂) := by
  filter_upwards [a,b,Lp.coeFn_add X₁ X₂] with z h j e
  obtain ⟨s,p,u⟩ := h
  obtain ⟨t,q,v⟩ := j
  exact ⟨s+t,add_pos_of_pos_of_nonneg p q,by rw [e,Pi.add_apply,u,v,add_smul]⟩

theorem forward_pair (n : V ≠ 0) (a : Forward V X₁) (b : Forward V X₂) :
    0 < ⟪X₁,X₂⟫ := by
  let P := ContinuousLinearMap.id ℝ MaxwellGroup.State
  have v {X : MaxwellGroup.State} (k : X ≠ 0) : Visible X P :=
    Visible.of_fiber le_rfl P (ContinuousLinearMap.id ℝ MaxwellGroup.Fiber)
      (fun _ => Eventually.of_forall fun _ => rfl) k
  refine (v (X:=X₁) ((v n).bright a).nonzero).strict ?_
  filter_upwards [a,b] with z i j
  obtain ⟨s,p,x⟩ := i
  obtain ⟨t,q,y⟩ := j
  exact ⟨t/s,div_pos q p,by rw [x,y,smul_smul,div_mul_cancel₀ t p.ne']⟩

variable (d : Loaded b W S w Λ) {i : Fin 6} {u : ℝ≥0∞}

theorem released_forward (r : i = 0 ∨ i = 2) (p : 0 < u) :
    Forward (entry d) (relaxed d.profile.data i u) := by
  unfold relaxed
  split
  · exact share_forward d r
  rename_i g
  exact forward_response d r (ENNReal.toReal_pos p.ne' g)

theorem released_along (r : i = 0 ∨ i = 2) (u : ℝ≥0∞) :
    Along (entry d) (relaxed d.profile.data i u) := by
  rcases eq_or_ne u 0 with h|h
  · simp [h,relaxed,response_zero,along_zero]
  exact (released_forward d r (bot_lt_iff_ne_bot.mpr h)).along

theorem remaining_forward (r : i = 0 ∨ i = 2) (p : u ≠ ⊤) :
    Forward (entry d) (Relaxation.share d.profile.data i - relaxed d.profile.data i u) := by
  rw [relaxed,ite_eq_right p]
  exact dominated_response d r ENNReal.toReal_nonneg

theorem remaining_along (r : i = 0 ∨ i = 2) (u : ℝ≥0∞) :
    Along (entry d) (Relaxation.share d.profile.data i - relaxed d.profile.data i u) := by
  rcases eq_or_ne u ⊤ with h|h
  · simp [h,relaxed,along_zero]
  exact (remaining_forward d r h).along

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
