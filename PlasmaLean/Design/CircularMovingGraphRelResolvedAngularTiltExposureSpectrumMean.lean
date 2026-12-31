/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumTrace

/-! # The tritium angular mean preserves the speed budget -/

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
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem speed_integrable (a : TestProfile H) (z : Space) :
    Integrable (fun p : Space => H (z,1,p) * speedSq p) := by
  have c : Continuous speedSq := by
    have k : Continuous (fun p : Space => Collision.H (masses 1) p) := by
      unfold Collision.H
      fun_prop
    exact ((k.inv₀ fun p => (Collision.H_pos (masses_pos 1) p).ne').smul continuous_id).norm.pow 2
  have e : Continuous (fun p : Space => H (z,1,p)) :=
    a.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine (e.mul c).integrable_of_hasCompactSupport ?_
  apply hasCompactSupport_of_vanish (a.compact.isCompact.image (continuous_snd.comp continuous_snd))
  intro p h
  have m : (z,1,p) ∉ tsupport H := fun k => h ⟨_,k,rfl⟩
  rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport m,zero_mul]

theorem quarter_speed (a : Integrable (fun p => f p * speedSq p)) :
    Integrable (fun p => quarter f p * speedSq p) ∧
      (∫ p, quarter f p * speedSq p) = ∫ p, f p * speedSq p := by
  let g := fun p => f p * speedSq p
  let R (j : Turn) := (Bath.turnLinear (Real.pi/2) j).toLinearIsometryEquiv rfl
  have c (j) : MeasurePreserving (R j) volume volume := (R j).measurePreserving
  have m (j) : Integrable (fun p => g (R j p)) := (c j).integrable_comp_of_integrable a
  have k (j) : (∫ p, g (R j p)) = ∫ p, g p :=
    (c j).integral_comp ((R j).toHomeomorph.measurableEmbedding) _
  have h : (fun p => quarter f p * speedSq p) =
      (fun p => (∑ j : Turn, g (R j p))/6) := by
    funext p
    rw [quarter,Angular.average,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change f (R i p) * speedSq p = _
    simp only [g,speedSq,Average.V,Collision.H,norm_smul,(R i).norm_map]
  rw [h]
  have i := integrable_finsetSum Finset.univ (fun j _ => m j)
  refine ⟨i.div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun j _ => m j)]
  simp only [k,Finset.sum_const,Finset.card_univ,Turn,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  change _ = ∫ p, g p
  norm_num

theorem resting_speed (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    (∫ p, resting d₀ (z,1,p) * speedSq p) =
      ∫ p, launch x (chargeUnit ε) Y (z,1,p) * speedSq p := by
  intro Y
  let f := fun p => launch x (chargeUnit ε) Y (z,1,p)
  have h (p : Space) : resting d₀ (z,1,p) = (quarter f p + 3*quarter (quarter f) p)/4 :=
    scalar_mean (launch_split x _ _ z 1) (Tritium.even_T x _ _ z) p
  have i : Integrable (fun p => f p * speedSq p) :=
    speed_integrable (launch_test d₀.profile.data) z
  obtain ⟨j,k⟩ := quarter_speed i
  obtain ⟨u,m⟩ := quarter_speed j
  simp_rw [h,div_mul_eq_mul_div,add_mul,mul_assoc]
  rw [integral_div,integral_add j (u.const_mul 3),integral_const_mul,m,k]
  change _ = ∫ p, f p * speedSq p
  ring

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
