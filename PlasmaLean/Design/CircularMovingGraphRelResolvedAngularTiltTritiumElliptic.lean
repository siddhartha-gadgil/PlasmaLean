/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumVariance

/-! # Directional variances of the launched tritium lie within a factor of three -/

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
open Velocity LaunchStress

variable {l N : ℝ} {S : Space →ₗ[ℝ] Space}

theorem tensor_upper (k : Moments) (l C N : ℝ)
    (lo : ∀ e : Space, ‖e‖ = 1 →
      -(2/5) * N ≤ tensor (k.adjust weights l) (axes S) e * C)
    {e : Space} (n : ‖e‖ = 1) :
    tensor (k.adjust weights l) (axes S) e * C ≤ (4/5) * N := by
  let D := C/(l^2*k.Q)
  let B := (2/5)*N - D * thirdTrace S
  let H := D • S + B • LinearMap.id
  have m (v : Space) (h : ‖v‖ = 1) :
      ⟪H v,v⟫ = tensor (k.adjust weights l) (axes S) v * C + (2/5)*N := by
    rw [Moments.adjusted,deviator]
    simp only [H,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h]
    unfold B D
    ring
  have p (v : Space) (h : ‖v‖ = 1) : 0 ≤ ⟪H v,v⟫ := by
    rw [m v h]
    linarith only [lo v h]
  have t := ShapeBound.psd_trace H p n
  rw [m e n] at t
  simp only [H,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,frame.orthonormal.1,
    one_pow,mul_one,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,B,thirdTrace] at t
  linarith only [t]

variable {a : Preparation} {x : Zone a c 1} {q P Rₘ C : ℝ} {j : Space}

theorem directional (u : (calibrated x).Physical q l P Rₘ C j S) (h : 0 < l)
    (p : 0 < P + thirdTrace S) :
    ∃ B > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
      vv ((calibrated x).T.mass) e ((calibrated x).profile q l P j S).T ∈ Icc B (3*B) := by
  let b := calibrated x
  let k := b.moments l
  let N := b.number l P S
  let c := k.adjust weights l
  have g : 0 < N := div_pos p (mul_pos (pow_pos h _) k.total_pos)
  have w := weight_pos b.T l
  have lo (e) (n : ‖e‖ = 1) :
      -(2/5)*(N * Velocity.W b.T l) ≤ tensor c (axes S) e * W₂ b.T l := by
    rw [← mul_assoc]
    exact quadratic_weight (a:=0) (tritium x) (show (0:ℝ)<1/2 by norm_num) h
      (fun y => (u.T.value y).1) n
  refine ⟨3/10*l^2*(N * Velocity.W b.T l),by positivity,?_⟩
  intro e n
  have high := tensor_upper k l (W₂ b.T l) (N * Velocity.W b.T l) lo n
  change vv b.T.mass e (b.profile q l P j S).T ∈ _
  dsimp only [vv,Mixture.profile,Mixture.modulate]
  rw [density_VV b.T _ _ _ _ _ h,n,one_pow,mul_one]
  change 1/2*l^2*(N*Velocity.W b.T l + W₂ b.T l*tensor c (axes S) e) ∈ _
  change tensor c (axes S) e * W₂ b.T l ≤ _ at high
  constructor <;>
    linarith only [mul_le_mul_of_nonneg_left (lo e n) (sq_nonneg l),
      mul_le_mul_of_nonneg_left high (sq_nonneg l)]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
