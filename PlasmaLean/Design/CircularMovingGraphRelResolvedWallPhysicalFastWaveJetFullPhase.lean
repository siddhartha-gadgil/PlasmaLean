/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullMask

/-! # The full angular phase at arbitrary extended exposure -/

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
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
def modal (_d : Loaded b W S w Λ) (k : Mode) (z : Species.Phase) :=
  piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) k z.2.1 z.1 z.2.2

def state (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) (z : Species.Phase) :=
  ∑ k, attenuate A k z.2 * modal d k z

def realTime (α : Fin 6 → ℝ) (s : ℝ) (i : Fin 6) := ENNReal.ofReal (α i*s)

variable (d : Loaded b W S w Λ)

theorem modal_test (k : Mode) : TestProfile (modal d k) := by
  refine ⟨fun i => (piece_smooth d.profile.data k i).of_le (by simp),?_⟩
  obtain ⟨A,_,h⟩ := piece_ball d.profile.data
  apply HasCompactSupport.intro (cylinder_compact A b.Rₘ)
  intro z n
  by_contra y
  have v := h k z.2.1 z.1 z.2.2 (show modal d k z ≠ 0 from y)
  exact n ⟨mem_closedBall_zero_iff.mpr v.1,mem_univ _,mem_closedBall_zero_iff.mpr v.2⟩

theorem state_real (h : ∀ i, 0 ≤ α i) (p : 0 ≤ s) :
    state d (realTime α s) = moving d α s := by
  funext z
  unfold state moving Angular.angular limitTrace Angular.evolve
  apply Finset.sum_congr rfl
  intro k _
  by_cases v : k = .scalar
  · simp [v,attenuate,level,modal,piece]
  by_cases y : z.2.2 = 0
  · simp [attenuate,v,y,modal,piece,part_at_zero _ v]
  simp only [attenuate,ite_eq_right v,ite_eq_right y,decay,realTime,ENNReal.ofReal_ne_top,
    ite_false,ENNReal.toReal_ofReal (mul_nonneg (h _) p),Mixed.clock,modal,piece]
  congr 2
  ring

theorem slot_eq (A : Fin 6 → ℝ≥0∞) (i : Fin 6) :
    Angular.slot (state d A) i =
      if A i = ⊤ then Angular.slot (modal d .scalar) i
      else Angular.slot (moving d (fun i => (A i).toReal) 1) i := by
  split
  · rename_i g
    funext z
    unfold Angular.slot state
    rw [Finset.sum_eq_single_of_mem Mode.scalar (Finset.mem_univ _)]
    · simp [attenuate]
    intro k _ h
    simp [attenuate,h,decay,g]
  rename_i g
  rw [← state_real d (fun i => ENNReal.toReal_nonneg) zero_le_one]
  funext z
  simp [Angular.slot,state,attenuate,realTime,ENNReal.ofReal_toReal g]

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
