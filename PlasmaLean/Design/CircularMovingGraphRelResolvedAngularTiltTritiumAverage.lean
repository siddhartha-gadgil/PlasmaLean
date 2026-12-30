/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumRegular

/-! # The time-integrated angular slope for fixed and fast tritium -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

def scaledFlux (r : Measurement d) (i : Fin 6) (a : Space → ℝ) (E : Space) (t : ℝ) :=
  2/t^2 * totalFlux r i a E t

theorem mean_slope {f Q : ℝ → ℝ} {Y : ℝ}
    (hf : ContinuousOn f (Icc 0 10)) (q : Tendsto Q (𝓝[>] 0) (𝓝 Y))
    (k : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), f t = t * Q t) :
    Tendsto (fun t => 2/t^2 * ∫ s in Ioc 0 t, f s) (𝓝[>] 0) (𝓝 Y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨δ,j,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp q (ε/3) (by positivity))
  filter_upwards [Ioc_mem_nhdsGT j,Ioc_mem_nhdsGT (show 0 < (10:ℝ) by norm_num)] with t ht u
  have l : Ioc (0:ℝ) t ⊆ Icc 0 10 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right u.2)
  have a : IntegrableOn f (Ioc 0 t) := (hf.integrableOn_compact isCompact_Icc).mono_set l
  have b : IntegrableOn (fun s => s * Y) (Ioc (0:ℝ) t) :=
    (((continuous_id.mul continuous_const).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set l
  have e : 2/t^2 * (∫ s in Ioc 0 t, s * Y) = Y := by
    rw [integral_mul_const,← intervalIntegral.integral_of_le ht.1.le,integral_id]
    have m := ht.1
    field_simp
    ring
  rw [dist_eq_norm,← e,← mul_sub,← integral_sub a b,norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2/t^2)]
  have c : ‖∫ s in Ioc 0 t, f s - s*Y‖ ≤ (ε/3)*t^2 := by
    refine (norm_integral_le_of_norm_le (integrableOn_const (C:=t*(ε/3))
      measure_Ioc_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right u.2) k] with s hs f₀
      have y : dist (Q s) Y < ε/3 := h ⟨hs.1,hs.2.trans ht.2⟩
      rw [f₀,← mul_sub,norm_mul,Real.norm_of_nonneg hs.1.le,← dist_eq_norm]
      exact mul_le_mul hs.2 y.le dist_nonneg ht.1.le
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1.le,sub_zero]
    ring
  refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2/t^2)).trans_lt ?_
  have y := ht.1
  field_simp
  linarith

theorem fixed_limit (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (ca : ContDiff ℝ ∞ a)
    (ka : HasCompactSupport a) (E : Space) :
    Tendsto (fun t => charges (chargeUnit ε) 1 * scaledFlux r 1 a E t)
      (𝓝[>] 0) (𝓝 (reader a E (isolated d₀ 1))) := by
  obtain ⟨Q,j,k⟩ := fixed_slope d₀ r p (value_mem ca.continuous ka) E
  have y := mean_slope (continuousOn_const.mul (flux_cont r p 1 E ca ka)) j k
  refine y.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.mul_apply,integral_const_mul,scaledFlux,totalFlux]
  ring

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
