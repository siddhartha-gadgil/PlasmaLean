/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumColdSeed

/-! # Damping preserves continuity of the tritium stress symbol -/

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

variable (a : Spectrum)
theorem multiplier_mem (t : ℝ) (y : Species.Momentum) : a.multiplier t y ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_,(le_abs_self _).trans ((a.mask t).bd y)⟩
  unfold multiplier
  split
  · exact le_rfl
  exact (Real.exp_pos _).le

theorem symbol_cont {G : Species.Momentum → Space} (c : Continuous G)
    (z : ∀ i, G (i,0) = 0) (t : ℝ) :
    Continuous (fun y => a.multiplier t y • G y) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  have g : Continuous (fun p : Space => G (i,p)) :=
    c.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases e : p = 0
  · subst p
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have v : Tendsto (fun p => ‖G (i,p)‖) (𝓝 0) (𝓝 0) := by
      simpa only [z,norm_zero] using (g.tendsto 0).norm
    simp only [z,smul_zero,sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v (fun _ => norm_nonneg _)
    intro p
    dsimp only
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((a.mask t).bd _)
  suffices v : ContinuousAt (fun p : Space => a.multiplier t (i,p)) p from v.smul g.continuousAt
  by_cases h : i ∈ a.lost
  · simp only [multiplier,h,true_or,ite_true]
    exact continuousAt_const
  have v : ContinuousAt (fun p : Space =>
      Real.exp (-(2*a.k i/‖p‖^3)*max 0 t)) p := by fun_prop (disch := positivity)
  apply v.congr
  filter_upwards [eventually_ne_nhds e] with p k
  simp only [multiplier,h,false_or,norm_eq_zero,ite_eq_right k]

def label (t : ℝ) (e : Space) (y : Species.Momentum) :=
  a.multiplier t y • Tritium.tag 1 e y

theorem label_cont (t : ℝ) (e : Space) : Continuous (a.label t e) := by
  apply a.symbol_cont (Tritium.tag_c 1 e)
  intro i
  simp [Tritium.tag,streamRow,Average.V]

theorem label_formula (t : ℝ) (e p : Space) : a.label t e (1,p) =
    a.multiplier t (1,p) • (⟪e,Average.V (masses 1) p⟫ • Average.V (masses 1) p) := by
  simp [label,Tritium.tag,streamRow,mobility,unitRate,charges]

theorem label_bound (t : ℝ) (n : ‖e‖ = 1) (p : Space) :
    ‖a.label t e (1,p)‖ ≤ speedSq p := by
  rw [label_formula,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((a.mask t).bd _)).trans ?_
  rw [norm_smul,speedSq,pow_two]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm ..).trans_eq
    (by rw [n,one_mul])) (norm_nonneg _)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
