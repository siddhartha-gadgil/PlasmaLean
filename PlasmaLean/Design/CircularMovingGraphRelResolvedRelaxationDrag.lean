/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationBright
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularActive

/-! # Positive radial weights preserve the direction of drag -/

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


namespace Relaxation
variable {D : Matched.Seed} {j : Space} {m l a : ℝ} {w : ℝ → ℝ}

def weighted (D : Matched.Seed) (a l m : ℝ) (j : Space) (w : ℝ → ℝ) (p : Space) :=
  w ‖p‖ • drag D a l m j p

theorem weighted_parallel (g : Invariant D.packet.f)
    (h : Integrable (weighted D a l m j w)) :
    ∃ r : ℝ, r • j = ∫ p, weighted D a l m j w p := by
  let R := (ℝ ∙ j).reflection
  have f : R j = j := (Submodule.reflection_eq_self_iff j).mpr
    (Submodule.mem_span_singleton_self j)
  have t (p : Space) : R (weighted D a l m j w p) = weighted D a l m j w (R p) := by
    have e := R.inner_map_map j p
    rw [f] at e
    have q := g (l⁻¹ • R p) (l⁻¹ • p) (by rw [norm_smul,norm_smul,R.norm_map])
    simp only [weighted,drag,map_smul,q,e,R.norm_map,Collision.H]
  apply Submodule.mem_span_singleton.mp
  apply (Submodule.reflection_eq_self_iff _).mp
  let U := R.toContinuousLinearEquiv.toContinuousLinearMap
  change U _ = _
  rw [← U.integral_comp_comm h]
  change (∫ p, R (weighted D a l m j w p)) = _
  simp only [t]
  exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _


theorem weighted_pos (g : Invariant D.packet.f)
    (v : ∀ r > 0, 0 < w r) (u : 0 < a) (p : 0 < l) (r : 0 < m) (b : j ≠ 0)
    (h : Integrable (weighted D a l m j w)) :
    0 < ⟪j, ∫ y, weighted D a l m j w y⟫ := by
  let f := fun y => D.packet.f (l⁻¹ • y) * ⟪j,y⟫^2
  let H := fun y => ⟪j,weighted D a l m j w y⟫
  have e (y) : H y = w ‖y‖ * a * f y / (‖y‖^3 * Collision.H m y) := by
    simp only [H,weighted,drag,f,real_inner_smul_right]
    ring
  have q : 0 ≤ᵐ[volume] H := by
    filter_upwards with y
    by_cases z : y = 0
    · simp [H,weighted,drag,z]
    rw [e]
    exact div_nonneg (mul_nonneg (mul_pos (v _ (norm_pos_iff.mpr z)) u).le (mul_nonneg (D.packet.p _) (sq_nonneg _)))
      (mul_nonneg (by positivity) (Collision.H_pos r _).le)
  rw [← integral_inner h]
  refine lt_of_le_of_ne (integral_nonneg_of_ae q) ?_
  intro z
  have k : H =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae q (h.const_inner j)).mp z.symm
  have i : f =ᵐ[volume] 0 := by
    filter_upwards [k] with y g
    by_cases m : y = 0
    · simp [f,m]
    rw [e] at g
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp g).resolve_right
      (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr m)) (Collision.H_pos r _).ne'))).resolve_left
      (mul_pos (v _ (norm_pos_iff.mpr m)) u).ne'

  have c : Continuous f :=
    (D.packet.c.comp (show Continuous (fun y : Space => l⁻¹ • y) by fun_prop)).mul
      ((continuous_const.inner continuous_id).pow 2)
  obtain ⟨y,t⟩ := hits_axis g p b
  exact t (congrFun (Measure.eq_of_ae_eq i c continuous_zero) y)

theorem weighted_strict (g : Invariant D.packet.f)
    (v : ∀ r > 0, 0 < w r) (u : 0 < a) (p : 0 < l) (r : 0 < m) (b : j ≠ 0)
    (h : Integrable (weighted D a l m j w)) :
    ∃ t : ℝ, 0 < t ∧ (∫ y, weighted D a l m j w y) = t • j := by
  obtain ⟨t,k⟩ := weighted_parallel g h
  have i := weighted_pos g v u p r b h
  rw [← k,real_inner_smul_right,real_inner_self_eq_norm_sq] at i
  exact ⟨t,pos_of_mul_pos_left i (sq_nonneg _),k.symm⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
