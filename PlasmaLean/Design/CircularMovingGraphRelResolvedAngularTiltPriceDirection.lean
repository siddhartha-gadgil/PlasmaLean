/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPrices

/-! # When the polarization sees the growing coefficient -/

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


namespace Sensor

variable (d : BalancedPulse b W S w Λ L F hi rate) (D : Set Space) (e : Space)

/-- A direction orthogonal to the launch current almost everywhere on
the observation region. The intercept may still be nonzero. -/
def Perpendicular (_d : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (e : Space) : Prop :=
  ∀ᵐ z ∂volume.restrict D, ⟪e,(J.state w Λ (S (w/Λ))).current z⟫ = 0

theorem constant_price (n : Perpendicular d D e) (s t : ℝ) :
    price D e (affine d s t) = price D e (intercept d) := by
  have z : pair d D e = 0 := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [pair_ae d D e,n,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
      obtain ⟨_,_,_,_,f,_⟩ := j
      rw [u,mul_zero,neg_zero] at f
      exact f.trans v.symm
    apply Lp.ext
    filter_upwards [pair_ae d D e,n,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
    obtain ⟨_,_,_,_,_,f⟩ := j
    rw [u,mul_zero,neg_zero] at f
    exact f.trans v.symm
  rw [price,← affine_probe,z]
  simp only [Prod.fst_zero,Prod.snd_zero,smul_zero,add_zero]
  rfl

theorem price_smul (a : ℝ) (B : MaxwellGroup.State) :
    price D e (a • B) = price D e B * a^2 := by
  rw [price,price,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem simplex_price (n : ¬ Perpendicular d D e)
    (j : ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), 0 < price D e (affine d s t))
    (z : ℝ × ℝ) (i : z ∈ triangle) : 0 < price D e (simplexSlope d z.1 z.2) := by
  obtain ⟨⟨p,q⟩,m⟩ := i
  change z.1 + z.2 ≤ 1 at m
  rcases m.eq_or_lt with g | g
  · apply price_pos
    intro h
    apply n
    apply mixed_kernel d D e (σ:=z.1) p
    rw [simplexSlope,show 1-z.1-z.2 = 0 by linarith,zero_smul,add_zero,
      map_add,map_smul,map_smul] at h
    rw [Onset.Skew.blend,show 1-z.1 = z.2 by linarith]
    exact h
  have v : 0 < 1-z.1-z.2 := by linarith
  rw [simplexSlope_interior d v,price_smul]
  exact mul_pos (j _ (div_nonneg p.1 v.le) _ (div_nonneg q.1 v.le)) (pow_pos v _)

theorem quadratic_price (n : ¬ Perpendicular d D e)
    (j : ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), 0 < price D e (affine d s t)) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      price D e (affine d s t) ∈ Icc (a*(1+s+t)^2) (b*(1+s+t)^2) := by
  have ct : Continuous (fun z : ℝ × ℝ => price D e (simplexSlope d z.1 z.2)) := by
    have c : Continuous (fun z : ℝ × ℝ => probe D e (simplexSlope d z.1 z.2)) :=
      (probe D e).continuous.comp (simplexSlope_cont d)
    exact (continuous_const.mul (c.norm.pow 2)).div_const _
  obtain ⟨a,i,b,k,h⟩ := triangle_bound ct (simplex_price d D e n j)
  refine ⟨a,i,b,k,?_⟩
  intro s p t q
  rw [← normalization d p q,price_smul]
  obtain ⟨h₁,h₂⟩ := h _ (in_triangle p q)
  exact ⟨mul_le_mul_of_nonneg_right h₁ (sq_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
