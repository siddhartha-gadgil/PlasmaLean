/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumMain
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationUniformEnergy

/-! # Every total and polarized electric recording at arbitrary rates -/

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

open Onset.Relaxation
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem scale_pos (α : Fin 6 → ℝ) (t : ℝ) : 0 < scale α t := zero_lt_one.trans_le (scale_one ..)

theorem model_bound :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ t > (0:ℝ),
      ‖model d₀ α t‖ ≤ C * scale α t := by
  obtain ⟨B,p,k⟩ := signal_bounded d₀
  have c := Relaxation.ceiling_pos d₀
  refine ⟨B+2*Relaxation.ceiling d₀,by positivity,fun α a t m => ?_⟩
  have h := profile_upper d₀ (identity_visible d₀) ContinuousLinearMap.norm_id_le
    (mul_nonneg (a 0) m.le) (mul_nonneg (a 2) m.le)
  rw [ContinuousLinearMap.id_apply,← add_mul] at h
  rw [model,add_mul]
  refine (norm_add_le ..).trans (add_le_add
    ((k _).trans (le_mul_of_one_le_right p.le (scale_one ..))) ?_)
  rw [dipoles,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.norm_of_nonneg (inv_nonneg.mpr m.le),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [inv_mul_le_iff₀ m,mul_left_comm,mul_comm t]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ c.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) m.le)
  rw [min_mul_of_nonneg _ _ m.le,inv_mul_cancel₀ m.ne',min_comm]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G : ℝ}

theorem actual_energy (a : Readout d₀ dc P Y G) (h : t ∈ Ioc (0:ℝ) 10) :
    Y t / t^4 = pressureUnit * SI.light^3 * ‖P (normalizedChange dc t)‖^2 / 8 := by
  rw [show t^4=t^2*t^2 by ring,← div_div,a.energy t h,normalized_velocity,
    map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Real.norm_of_nonneg (inv_nonneg.mpr h.1.le),energyRate]
  ring

/-- Absolute error in the observed quartic coefficient, divided by the
square of the clipped active strength. The same time works for every
readout, including time-dependent choices of windows and polarization. -/
theorem energy (p : 0 < δ) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G : ℝ},
      Readout d₀ d P Y G → ∀ t ∈ Ioc (0:ℝ) σ,
      |Y t/t^4 - pressureUnit * SI.light^3 * ‖P (model d₀ α t)‖^2 / 8| ≤
        δ * (scale α t)^2 := by
  obtain ⟨C,k,g⟩ := model_bound d₀
  obtain ⟨ε,u,e⟩ := energy_close p k
  obtain ⟨σ,l,h⟩ := all_rates d₀ u
  refine ⟨σ,l,?_⟩
  intro α a d r H _ _ P Y G m t ht
  have s := scale_pos α t
  have j := actual_energy d₀ m (Ioc_subset_Ioc_right (l.2.trans (by norm_num)) ht)
  let x := ‖P (normalizedChange d t)‖ / (2 * scale α t)
  let y := ‖P (model d₀ α t)‖ / (2 * scale α t)
  have b : y ≤ C := (div_le_iff₀ (by positivity : 0 < 2*scale α t)).mpr
    (((contraction m.bound _).trans (g α a t ht.1)).trans
      (mul_le_mul_of_nonneg_left (by linarith) k.le))
  have w : |x-y| ≤ ε := by
    unfold x y
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2 * scale α t),
      div_le_iff₀ (by positivity)]
    refine (abs_norm_sub_norm_le ..).trans ?_
    rw [← map_sub]
    exact ((contraction m.bound _).trans (h α a d r t ht)).trans
      (mul_le_mul_of_nonneg_left (by linarith) u.le)
  have o := e x y (by unfold x; positivity) (by unfold y; positivity) b w
  rw [j,← div_le_iff₀ (pow_pos s 2),← abs_of_pos (pow_pos s 2),← abs_div]
  convert o using 2
  unfold x y energyRate
  ring

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
