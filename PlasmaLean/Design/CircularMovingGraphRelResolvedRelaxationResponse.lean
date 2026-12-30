/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLimit

/-! # The measured dipole deficit at each scaled time -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem multiplier (i j : Fin 6) (s r : ℝ) :
    unitRate i j * lost s r = -s * decayRate (twice (unitRate i) j / r^3) s := by
  by_cases z : j = i
  · subst j
    by_cases h : s = 0
    · simp [lost,h]
    simp only [unitRate,ite_true,twice,lost,one_mul,mul_one,decayRate,ite_eq_right h]
    field_simp
    ring
  simp [unitRate,twice,z,decayRate]

include l

theorem radial_cut (i : Fin 6) (f : ℝ → ℝ) (z : Space) (p : Species.Momentum) :
    radial Z q Y i f (z,p) • cutoffWeight q R p =
      radial Z q Y i f (z,p) • Species.weight masses (charges q) p := by
  by_cases b : p ∈ CapLocal.slab R
  · rw [cutoffWeight,indicator_of_mem b]
  obtain ⟨_,_,j⟩ := piece_ball l
  have h : piece Z q Y .dipole p.1 z p.2 = 0 :=
    not_ne_iff.mp fun a => b ⟨trivial,mem_closedBall_zero_iff.mpr (j _ _ _ _ a).2⟩
  simp [radial,h]

theorem response_eq (i : Fin 6) (h : 0 ≤ t) :
    response l i t = (-t) • transient l i t := by
  apply Lp.ext
  filter_upwards [toCurrent_eq q R (lost_mem l i h),
    Lp.coeFn_smul (-t) (transient l i t),transient_ae l i h] with z a b c
  rw [response,a,b,Pi.smul_apply,c,← integral_smul,currentPart]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [radial_cut l]
  simp only [radial,multiplier,contribution,smul_smul,mul_assoc]

theorem response_zero (i : Fin 6) : response l i 0 = 0 := by
  rw [response_eq l i le_rfl,neg_zero,zero_smul]

theorem response_pair (p : ∀ i, 0 ≤ α i) (h : 0 ≤ t) :
    response l 0 (α 0*t) + response l 2 (α 2*t) =
      (-t) • pulseSlope l α t := by
  rw [response_eq l 0 (mul_nonneg (p 0) h),response_eq l 2 (mul_nonneg (p 2) h),
    pulseSlope,smul_add,smul_smul,smul_smul,neg_mul,neg_mul,mul_comm t,mul_comm t]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
