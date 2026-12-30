/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseCut

/-! # A compact radial cutoff equal to one on any smooth annular datum -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace PolynomialPackets


def cover (R r : ℝ) (z : Species.Phase) :=
  outer R z.1 * outer R z.2.2 * innerCut r z.2.2

theorem cover_radial {R r : ℝ} (p : 0 < R) (q : 0 < r) :
    Radial (fun _ => cover R r) := by
  refine ⟨⟨?_,R+1,by positivity,r/2,half_pos q,?_⟩,?_⟩
  · intro i
    change ContDiff ℝ ∞ (fun z : ℝ × Space × Space =>
      outer R z.2.1 * outer R z.2.2 * innerCut r z.2.2)
    exact (((outer_smooth _).comp (contDiff_fst.comp contDiff_snd)).mul
      ((outer_smooth _).comp (contDiff_snd.comp contDiff_snd))).mul
        ((inner_smooth _).comp (contDiff_snd.comp contDiff_snd))
  · intro t z k
    obtain ⟨⟨x,y⟩,h⟩ := (mul_ne_zero_iff.mp k).imp_left mul_ne_zero_iff.mp
    exact ⟨outer_live p x,inner_live q h,outer_live p y⟩
  intro t x i p p' e
  simp only [cover,outer,innerCut,e]

theorem cut_exists (a : Angular.Annular H) :
    ∃ G : Species.Phase → ℝ, Radial (fun _ => G) ∧
      ∀ z, H z ≠ 0 → G z = 1 := by
  obtain ⟨r,q,e⟩ := a.inner
  obtain ⟨A,R,c⟩ := a.test.cylinder
  let B := max 1 (max A R)
  refine ⟨cover B r,cover_radial (one_pos.trans_le (le_max_left _ _)) q,?_⟩
  intro z h
  have k : z ∈ Angular.cylinder A R := by
    by_contra b
    exact h (c z b).1
  have m : ‖z.1‖ ≤ B :=
    (mem_closedBall_zero_iff.mp k.1).trans ((le_max_left _ _).trans (le_max_right _ _))
  have n : ‖z.2.2‖ ≤ B :=
    (mem_closedBall_zero_iff.mp k.2.2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have s : r ≤ ‖z.2.2‖ := le_of_not_gt fun u => h (e _ u.le)
  rw [cover,outer_full m,outer_full n,inner_full q s,mul_one,mul_one]

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
