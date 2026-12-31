/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumConverge

/-! # The compactified exposure profile is continuous and bounded -/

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
namespace Spectrum

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem Path.slope_limit (h : a.Path R y α) {s : ℝ} :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).slope d₀ s) atTop
      (𝓝 (a.slope d₀ s)) := by
  obtain ⟨B,_,k⟩ := driver_bounded d₀
  unfold slope applyTo
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖current (chargeUnit ε) L‖ * B) ?_ ?_ ?_ ?_
  · intro n
    have c := (driver_cont d₀ (atTime (α n) (y n)⁻¹)).mono
      (show Icc (0:ℝ) s ⊆ Ici 0 from Icc_subset_Ici_self)
    exact (integrable _ _ (L:=L) c).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact (kernel_contract _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (k _ t v.1.le) (norm_nonneg _))

  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (show ∀ᵐ u ∂volume, u ≠ s by rw [ae_iff]; simp)] with t v j
  exact h.kernel_limit d₀ (sub_pos.mpr (lt_of_le_of_ne v.2 j)) v.1

theorem slope_bounded :
    ∃ C > (0:ℝ), ∀ a : Spectrum, ∀ s ∈ Ioc (0:ℝ) 1, ‖a.slope d₀ s‖ ≤ C := by
  obtain ⟨B,p,k⟩ := driver_bounded d₀
  let C := ‖current (chargeUnit ε) L‖ * B
  have l : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,fun a s m => ?_⟩
  unfold slope applyTo
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact (kernel_contract _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (k _ t v.1.le) (norm_nonneg _))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le m.1.le,sub_zero]
  exact (mul_le_of_le_one_left l m.2).trans (le_add_of_nonneg_right zero_le_one)

theorem signal_bounded :
    ∃ C > (0:ℝ), ∀ a : Spectrum, ‖a.signal d₀‖ ≤ C := by
  obtain ⟨C,p,k⟩ := slope_bounded d₀
  refine ⟨2*C,by positivity,fun a => ?_⟩
  rw [signal,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact k a t v
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]

theorem Path.signal_limit (h : a.Path R y α) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).signal d₀) atTop
      (𝓝 (a.signal d₀)) := by
  obtain ⟨C,_,k⟩ := slope_bounded d₀
  unfold signal
  apply Tendsto.const_smul
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · intro n
    have c := ((atTime (α n) (y n)⁻¹).slope_cont d₀).mono
      (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)
    exact (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact k _ t v

  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
  exact h.slope_limit d₀

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
