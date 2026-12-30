/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticIdentity

/-! # Exponential discount of a quartic continuation -/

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exp_power {a : ℝ} (p : 0 < a) (d : ℕ) :
    Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) * (-(n:ℝ))^d) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop p)).const_mul ((-a⁻¹)^d)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (-a⁻¹)^d * ((a*n)^d * Real.exp (-(a*n))) = Real.exp (-a*n) * (-(n:ℝ))^d
  rw [← mul_assoc,← mul_pow,← mul_assoc,neg_mul,inv_mul_cancel₀ p.ne',neg_mul,
    one_mul,neg_mul,mul_comm]

/-- A quartic fit on the positive axis forces the analytic part to decay under
every strictly positive exponential discount along negative integers. -/
theorem flat_decay {H : ℝ → E} (h : AnalyticOnNhd ℝ H univ)
    (Z P W : E) (D : ℝ)
    (r : ∀ s > (0:ℝ), ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D)
    {a : ℝ} (p : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • H (-(n:ℝ))) atTop (𝓝 0) := by
  let G (s : ℝ) := (s^2/2) • Z + s • P - W
  have c : Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) •
      (G (-(n:ℝ)) + H (-(n:ℝ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have z := (((exp_power p 2).pow 2).div_const 4).mul_const D
    rw [zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul] at z
    have v := z.sqrt
    rw [Real.sqrt_zero] at v
    refine v.congr' (Eventually.of_forall fun n => ?_)
    change _ = ‖Real.exp (-a*(n:ℝ)) • (G (-(n:ℝ)) + H (-(n:ℝ)))‖
    rw [← Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_eq_abs,mul_pow |Real.exp _| _ 2,sq_abs]
    unfold G
    rw [extend h Z P W D r]
    congr 1
    ring
  have g : Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • G (-(n:ℝ))) atTop (𝓝 0) := by
    have z := (((exp_power p 2).div_const 2).smul_const Z).add
      ((exp_power p 1).smul_const P) |>.sub ((exp_power p 0).smul_const W)
    simp only [zero_div,zero_smul,add_zero,sub_zero,pow_one,pow_zero,mul_one] at z
    simpa only [G,smul_sub,smul_add,smul_smul,← mul_div_assoc] using z
  simpa only [smul_add,add_sub_cancel_left,sub_zero] using c.sub g

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
