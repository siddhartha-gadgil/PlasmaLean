/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedContinuation

/-! # A lower bound on a fixed band suffices for the analytic obstruction -/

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

namespace Helium

namespace Sampling

variable {H : ℝ → MaxwellGroup.State} {U : Set Space} {E : Space}

theorem decay (Q : Energy) (Z P W : MaxwellGroup.State)
    (h : AnalyticOnNhd ℝ H univ) (c : ℝ)
    (j : ∀ m : ℕ,
      let s := sampleTime m
      let G := (s^2/2) • Z + s • P - W + H s
      Q G G = s^4/4*c)
    (k : ∀ X, ‖Sensor.probe U E X‖^2 ≤ Q X X) {a : ℝ} (p : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • Sensor.probe U E (H (-(n:ℝ))))
      atTop (𝓝 0) := by
  let G (s : ℝ) := (s^2/2) • Z + s • P - W
  let T := Sensor.probe U E
  have r (s : ℝ) : ‖T (G s + H s)‖^2 ≤ s^4/4*c :=
    (k _).trans_eq (continuation Q Z P W h c j s)
  have v : Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • T (G (-(n:ℝ)) + H (-(n:ℝ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have z := (((exp_power p 2).pow 2).div_const 4).mul_const c
    rw [zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul] at z
    have y := z.sqrt
    rw [Real.sqrt_zero] at y
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ y
    intro n
    rw [← Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_eq_abs,mul_pow |Real.exp _| _ 2,sq_abs]

    apply Real.sqrt_le_sqrt
    apply (mul_le_mul_of_nonneg_left (r (-(n:ℝ))) (sq_nonneg _)).trans_eq
    ring
  have g : Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • T (G (-(n:ℝ)))) atTop (𝓝 0) := by
    have z := (((exp_power p 2).div_const 2).smul_const (T Z)).add
      ((exp_power p 1).smul_const (T P)) |>.sub ((exp_power p 0).smul_const (T W))
    simp only [zero_div,zero_smul,add_zero,sub_zero,pow_one,pow_zero,mul_one] at z
    simpa only [G,map_sub,map_add,map_smul,smul_sub,smul_add,smul_smul,← mul_div_assoc] using z
  simpa only [map_add,smul_add,add_sub_cancel_left,sub_zero] using v.sub g

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
