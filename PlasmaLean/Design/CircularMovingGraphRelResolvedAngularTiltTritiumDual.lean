/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumDuhamel

/-! # Removing the propagation delay in every fixed linear reading -/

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

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

theorem delay_estimate (ψ : MaxwellGroup.State →L[ℝ] ℝ) {η : ℝ} (p : 0 < η)
    (pK : 0 < K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ I : ℝ → MaxwellGroup.State, Integrable I →
      (∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t), ‖I s‖ ≤ K*s) →
      ‖shifted ψ I t - 2/t^2 * ∫ s in Ioc 0 t, ψ (I s)‖ < η := by
  have n : 0 < η/(3*K) := by positivity
  obtain ⟨δ,l,w⟩ := shift_weak ψ n
  filter_upwards [Ioc_mem_nhdsGT l] with t ht
  intro I h y
  have j := ht.1
  rw [shifted,← mul_sub,← integral_sub (delay_int ψ h j.le)
    (ψ.integrable_comp h.integrableOn),norm_mul,Real.norm_of_nonneg
      (by positivity : 0 ≤ 2/t^2)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (integrableOn_const (C:=η/(3*K)*(K*t)) measure_Ioc_lt_top.ne) ?_)
    (by positivity : 0 ≤ 2/t^2)).trans_lt ?_
  · filter_upwards [y,ae_restrict_mem measurableSet_Ioc] with s a hs
    exact (w (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self t hs.1.le).trans ht.2⟩ _).trans
      (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left hs.2 pK.le)) n.le)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le j.le,sub_zero]
  field_simp
  linarith

theorem FastPath.delay (f : FastPath α θ)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t))
    (ha : MemLp a 2 volume) (E : Space) :
    Tendsto (fun t => reader a E (normalizedElectric dc t) -
      reader a E (normalizedElectric (device t) t) - (net dc a E t - net (device t) a E t))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ,j,K,k,h⟩ := f.gap r lim
  apply Metric.tendsto_nhds.mpr
  intro η p
  filter_upwards [Ioc_mem_nhdsGT j.1,delay_estimate (reader a E) p k] with t ht y
  have i := dc.evolution.whole.timeInt
  have i' := (device t).evolution.whole.timeInt
  have w := y _ (i.sub i') (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ht.2) (h t))
  rw [dist_zero_right,electric_pair ha E dc (device t) ht.1.le,
    net,net,← mul_sub,← integral_sub ((reader a E).integrable_comp i.integrableOn)
      ((reader a E).integrable_comp i'.integrableOn)]
  simp only [Pi.sub_apply,map_sub] at w
  exact w

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
