/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseMoment

/-! # The multiplier algebra separates position, species and momentum -/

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


variable (K : Set Species.Phase) [CompactSpace K]

theorem lift_multiplier {g : C(K,ℝ)}
    (q : ∀ a b n, g * (coeff K a * linear K b ^ n) ∈ limits K) :
    g ∈ multipliers K := by
  have t : (span K : Set C(K,ℝ)) ⊆ (fun f => g*f) ⁻¹' (limits K : Set C(K,ℝ)) := by
    intro f l
    change g * f ∈ limits K
    induction l using Submodule.span_induction with
    | mem y e =>
      obtain ⟨a,b,n,rfl⟩ := e
      exact q a b n
    | zero => rw [mul_zero]; exact (limits K).zero_mem
    | add _ _ _ _ m n => rw [mul_add]; exact (limits K).add_mem m n
    | smul r _ _ m => rw [mul_smul_comm]; exact (limits K).smul_mem r m
  exact fun _ h => closure_minimal t
    ((span K).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)) h

theorem coeff_multiplier (g : Coeff) : coeff K g ∈ multipliers K := by
  apply lift_multiplier
  intro a b n
  rw [← mul_assoc,show coeff K g * coeff K a = coeff K (g.prod a) by rfl]
  exact (span K).le_topologicalClosure (member K _ _ _)

theorem linear_multiplier (c : Space) : linear K c ∈ multipliers K :=
  lift_multiplier K fun a b n => linear_closed K a b c n

theorem separates : (multipliers K).SeparatesPoints := by
  intro z w ne
  by_contra! eq
  apply ne
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · let g : Coeff := ⟨fun _ x => ⟪x,z.val.1-w.val.1⟫,fun _ => contDiff_id.inner ℝ contDiff_const⟩
    have h := eq _ ⟨_,coeff_multiplier K g,rfl⟩
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
    rw [inner_sub_left]
    exact sub_eq_zero.mpr h
  · let g : Coeff := ⟨fun i _ => if i = z.val.2.1 then 1 else 0,fun _ => contDiff_const⟩
    have h := eq _ ⟨_,coeff_multiplier K g,rfl⟩
    by_contra h'
    simp [coeff,g,Ne.symm h'] at h
  have h := eq _ ⟨_,linear_multiplier K (z.val.2.2-w.val.2.2),rfl⟩
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
  rw [inner_sub_left]
  exact sub_eq_zero.mpr h

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
