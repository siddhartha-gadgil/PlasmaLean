/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestGrid

/-! # One common discrepancy threshold for bounded shifts of the forced field -/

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

namespace Mixed

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}


theorem shift_gap (h : Damped fast G X a A B) (slow : P →L[ℝ] H)
    {m : ℝ} (l : 0 < m) (R : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∃ η > (0:ℝ), ∀ J : H, ‖J‖ ≤ R →
    ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (Q : H →L[ℝ] K), ‖Q‖ ≤ 1 → m ≤ ‖Q (bias slow fast G X)‖ → ∀ r : ℝ,
      ∃ s, Five t s ∧ η ≤ |‖Q (response slow fast G s + J)‖^2 - r| := by
  obtain ⟨W,D,_,e⟩ := h.expansion slow
  obtain ⟨η,i,k⟩ := grid_shift _ _ W _ (half_pos h.pos) e l R
  filter_upwards [k,eventually_ge_atTop 1] with t u v
  have a := zero_lt_one.trans_le v
  refine ⟨η/((5*t)^4/4),by positivity,?_⟩
  intro J j K _ _ Q n g r
  obtain ⟨s,l,m⟩ := u J j Q n g r
  have p := a.trans_le (l.mem v).1
  have z := normalize_gap Q _ r l v m
  rw [smul_add,smul_smul,show 2/s^2 * (s^2/2) = 1 by field_simp,one_smul] at z
  exact ⟨s,l,z⟩

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
