/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailAbsorb

/-! # Quadratic expansion of the integrated response with an exponential remainder -/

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

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}


theorem Damped.expansion (h : Damped fast G X a A B) (slow : P →L[ℝ] H) :
    ∃ W : H, ∃ D : ℝ, 0 ≤ D ∧ ∀ s ≥ (0:ℝ),
      ‖(∫ t in Ioc 0 s, correction slow fast G t) -
        ((s^2/2) • slow X + s • bias slow fast G X + W)‖ ≤ D*Real.exp (-(a/2)*s) := by
  obtain ⟨K,k⟩ := h.decay slow
  refine ⟨∫ t in Ioi 0, transient slow fast G X t,K/(a/2),
    div_nonneg k.nonneg k.positive.le,?_⟩
  intro s u
  have i : IntegrableOn (fun t : ℝ => t • slow X) (Ioc 0 s) :=
    (continuous_id'.smul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun _ => bias slow fast G X) (Ioc 0 s) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have l : IntegrableOn (fun t : ℝ => t • slow X + bias slow fast G X) (Ioc 0 s) :=
    i.add j
  have m := k.integrable.mono_set (show Ioc 0 s ⊆ Ioi 0 from fun _ v => v.1)
  have r : correction slow fast G = fun t =>
      transient slow fast G X t + (t • slow X + bias slow fast G X) := by
    funext t
    simp only [transient,sub_add_cancel]
  rw [r,integral_add m l,integral_add i j,integral_smul_const,
    ← intervalIntegral.integral_of_le (f:=fun t : ℝ => t) u,integral_id,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left u,zero_pow (by decide : 2 ≠ 0),sub_zero,add_comm _ (∫ t in Ioi 0, transient slow fast G X t),
    add_sub_add_right_eq_sub]
  exact k.remainder u

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
