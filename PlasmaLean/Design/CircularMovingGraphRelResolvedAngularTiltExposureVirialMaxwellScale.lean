/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMaxwellDrive

/-! # Time rescaling and sharp transfer of the uniform integrand error -/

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

variable {y : ℝ} {G : ℝ → MaxwellGroup.State}

theorem change_scaled (d : BalancedPulse b W S w Λ L F hi rate) (p : 0 < s) (u : 0 < y) :
    normalizedChange d (s/y) =
      (2*y/s^2) • ∫ t in Ioc (0:ℝ) (s/y), free (s/y-t) (y • (d.evolution.J t-current₀ d)) := by
  rw [change_eq d (div_pos p u).le]
  simp_rw [free_smul]
  rw [integral_smul,smul_smul]
  congr 1
  field_simp

theorem profile_scaled (G : ℝ → MaxwellGroup.State) (p : 0 < s) (u : 0 < y) :
    (2/s^2) • ∫ t in Ioc (0:ℝ) s, G t =
      (2*y/s^2) • ∫ t in Ioc (0:ℝ) (s/y), G (y*t) := by
  have j := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=s/y) G y
  rw [mul_zero,mul_div_cancel₀ _ u.ne',intervalIntegral.integral_of_le (div_pos p u).le,
    intervalIntegral.integral_of_le p.le] at j
  rw [← j,smul_smul]
  congr 1
  ring

theorem profile_maps (s : ℝ) (u : 0 < y) :
    MapsTo (fun t => y*t) (Icc 0 (s/y)) (Icc 0 s) :=
  fun _ a => ⟨mul_nonneg u.le a.1,(mul_le_mul_of_nonneg_left a.2 u.le).trans_eq
    (mul_div_cancel₀ _ u.ne')⟩

theorem transfer_bound (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < s) (u : 0 < y) (c : ContinuousOn G (Icc 0 s))
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (s/y)),
      ‖free (s/y-t) (y • (d.evolution.J t-current₀ d)) - G (y*t)‖ ≤ K) :
    ‖normalizedChange d (s/y) - (2/s^2) • ∫ t in Ioc (0:ℝ) s, G t‖ ≤ (2/s)*K := by
  have m : IntegrableOn (fun t => free (s/y-t) (y • (d.evolution.J t-current₀ d)))
      (Ioc 0 (s/y)) := by
    exact retarded_int (Y:=fun t => y • (d.evolution.J t-current₀ d))
      ((d.evolution.whole.timeInt.intervalIntegrable.sub intervalIntegrable_const).smul y)
      (div_pos p u).le
  have n : IntegrableOn (fun t => G (y*t)) (Ioc 0 (s/y)) :=
    (c.comp (continuous_const.mul continuous_id).continuousOn
      (profile_maps s u)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [change_scaled d p u,profile_scaled G p u,← smul_sub,← integral_sub m n,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae
    measure_Ioc_lt_top h) (by positivity : 0 ≤ 2*y/s^2)).trans_eq
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left (div_pos p u).le]
  field_simp

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
