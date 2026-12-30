/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseGate

/-! # Transfer of a uniform cutoff error to the phase norm -/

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


variable {G : Species.Phase → ℝ}

theorem test (h : Profile (fun _ => G)) : TestProfile G := by
  refine ⟨?_,?_⟩
  · intro i
    exact ((h.smooth i).comp (show ContDiff ℝ ∞ (fun z : Space × Space =>
      ((0:ℝ),z.1,z.2)) by fun_prop)).of_le (by simp)
  obtain ⟨R,_,r,_,b⟩ := h.support
  refine HasCompactSupport.intro (cylinder_compact R R) ?_
  intro z n
  by_contra e
  have v := b 0 z e
  exact n ⟨mem_closedBall_zero_iff.mpr v.1,trivial,mem_closedBall_zero_iff.mpr v.2.2⟩

theorem error_scale (h : MemLp G 2 Species.ν) {η : ℝ} (p : 0 < η) :
    ∃ r > (0:ℝ), ∀ F : Species.Phase → ℝ, MemLp F 2 Species.ν →
      (∀ z, ‖F z‖ ≤ ‖G z‖ * r) → Angular.Bound F η := by
  let A := Angular.size G
  have q : 0 ≤ A := Angular.size_nonneg _
  let r := η/(A+1)
  have u : 0 < r := by unfold r; positivity
  refine ⟨r,u,?_⟩
  intro F m e
  have a : Angular.Bound G A := ⟨h,le_rfl⟩
  refine Angular.Bound.of_eLpNorm m ((eLpNorm_mono m.aestronglyMeasurable
    (g:=r • G) ?_).trans ((a.smul r).eLp.trans ?_)) p.le
  · intro z
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg u.le,mul_comm]
    exact e z
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_pos u]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) u.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
