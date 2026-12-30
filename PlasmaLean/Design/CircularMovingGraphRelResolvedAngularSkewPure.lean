/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewMap

/-! # The pure-scattering limit has precisely the kernel of the projected current -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}



theorem mix_positive {a b : ℝ} (i : σ ∈ Icc (0:ℝ) 1) (p : 0 < a) (q : 0 < b) :
    0 < σ*a + (1-σ)*b := by
  rcases i.1.eq_or_lt with z | u
  · simpa [← z] using q
  exact add_pos_of_pos_of_nonneg (mul_pos u p) (mul_nonneg (sub_nonneg.mpr i.2) q.le)

theorem mixed_kernel (i : σ ∈ Icc (0:ℝ) 1) (g : Onset.Skew.blend σ (pair d D e) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    ∀ᵐ z ∂volume.restrict D, ⟪e,Y.current z⟫ = 0 := by
  intro Y
  let T := pair d D e
  have f : ∀ᵐ z ∂volume.restrict D, (Onset.Skew.blend σ T) z = 0 := by
    rw [show Onset.Skew.blend σ T = 0 from g]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [f,pair_ae d D e,Lp.coeFn_add (σ • T.1) ((1-σ) • T.2),
    Lp.coeFn_smul σ T.1,Lp.coeFn_smul (1-σ) T.2] with z o h u v w
  obtain ⟨a,p,b,q,l,m⟩ := h
  change T.1 z = _ at l
  change T.2 z = _ at m
  rw [Onset.Skew.blend,u,Pi.add_apply,v,w,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,l,m] at o
  apply (mul_eq_zero.mp (show (σ*a + (1-σ)*b) * ⟪e,Y.current z⟫ = 0 by
    linear_combination -o)).resolve_left (mix_positive i p q).ne'

theorem pair_pure (i : σ ∈ Icc (0:ℝ) 1) (g : Onset.Skew.blend σ (pair d D e) = 0) :
    pair d D e = 0 := by
  have h := mixed_kernel d D e i g
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [pair_ae d D e,h,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
    obtain ⟨_,_,_,_,n,_⟩ := j
    rw [u,mul_zero,neg_zero] at n
    exact n.trans v.symm
  apply Lp.ext
  filter_upwards [pair_ae d D e,h,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
  obtain ⟨_,_,_,_,_,n⟩ := j
  rw [u,mul_zero,neg_zero] at n
  exact n.trans v.symm

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
