/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSeparate

/-! # No cancellation after the triangular exposure average -/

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

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}


theorem integral_pos (g : ℝ → MaxwellGroup.State) (Φ : MaxwellGroup.State →L[ℝ] ℝ)
    (v : 0 < s) (c : IntegrableOn g (Ioc (0:ℝ) s))
    (p : ∀ t ∈ Ioc (0:ℝ) s, 0 < Φ (g t)) :
    0 < Φ (∫ t in Ioc (0:ℝ) s, g t) := by
  rw [← Φ.integral_comp_comm c]
  have y : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) s)] fun t => Φ (g t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t u => (p _ u).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae y) fun z => ?_
  have w := (integral_eq_zero_iff_of_nonneg_ae y (Φ.integrable_comp c)).mp z.symm
  have : NeZero (volume.restrict (Ioc (0:ℝ) s)) := by
    have u : volume (Ioc (0:ℝ) s) ≠ 0 := by
      rw [Real.volume_Ioc,sub_zero]
      exact (ENNReal.ofReal_pos.mpr v).ne'
    exact ⟨by simpa using u⟩
  obtain ⟨t,i,k⟩ := ((ae_restrict_mem measurableSet_Ioc).and w).exists
  exact (p t i).ne k.symm

variable (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem slope_pos (Φ : MaxwellGroup.State →L[ℝ] ℝ)
    (h : ∀ s ≥ (0:ℝ), ∀ t : ℝ, 0 < Φ (a.instant d₀ s t + V))
    (p : 0 < s) : 0 < Φ (a.slope d₀ s + s • V) := by
  have i := a.integrable (chargeUnit ε) (L:=L)
    ((driver_cont d₀ a).mono (show Icc (0:ℝ) s ⊆ Ici 0 from Icc_subset_Ici_self))
  have j := integrableOn_const (C:=V) (μ:=volume) (s:=Ioc (0:ℝ) s) measure_Ioc_lt_top.ne
  have k := integral_pos (fun t => a.instant d₀ t (s-t) + V) Φ p (i.add j)
    fun t m => h _ m.1.le _
  unfold instant at k
  rw [integral_add i j,setIntegral_const,Real.volume_real_Ioc_of_le p.le,sub_zero] at k
  exact k

theorem average_pos (Φ : MaxwellGroup.State →L[ℝ] ℝ)
    (h : ∀ s ≥ (0:ℝ), ∀ t : ℝ, 0 < Φ (a.instant d₀ s t + V)) :
    0 < Φ (a.signal d₀ + V) := by
  have i : IntegrableOn (a.slope d₀) (Ioc (0:ℝ) 1) := ((a.slope_cont d₀).mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)
    ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun t : ℝ => t • V) (Ioc (0:ℝ) 1) :=
    (continuous_id'.smul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have k := integral_pos (fun t => a.slope d₀ t + t • V) Φ zero_lt_one (i.add j)
    fun t m => a.slope_pos d₀ Φ h m.1
  rw [integral_add i j,integral_smul_const,← intervalIntegral.integral_of_le (f:=fun x : ℝ => x) zero_le_one,
    integral_id] at k
  have u : (2:ℝ) • ((∫ t in Ioc (0:ℝ) 1, a.slope d₀ t) + (((1:ℝ)^2-0^2)/2) • V) = a.signal d₀ + V := by
    simp only [smul_add,smul_smul,signal]
    norm_num
  rw [← u,map_smul,smul_eq_mul]
  exact mul_pos (by norm_num) k

/-- Every positive rim detects each direction, at every extended exposure
when the launch dipoles are still in the initial linear regime. -/
theorem signal_ne {a : Spectrum} (j : a.Fixed) (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    {A B : ℝ} (u : 0 ≤ A) (v₁ : 0 ≤ B) (n : ‖e‖ = 1) (pδ : 0 < δ) :
    Sensor.probe (Sensor.rim v w Λ δ) e (a.signal dc + shift dc A B) ≠ 0 := by
  obtain ⟨Φ,q,k⟩ := separate r p u v₁ n pδ
  exact fun f => (a.average_pos dc Φ (k a j)).ne (q _ f).symm

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
