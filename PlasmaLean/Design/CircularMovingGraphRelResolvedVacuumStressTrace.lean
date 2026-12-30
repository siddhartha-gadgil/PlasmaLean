/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressPressure

/-! # A directional upper bound from a nonnegative quadratic form in dimension three -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {a : Preparation} {c : ℝ} {x : Zone a c 1}
    {q l P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}

theorem psd_trace (H : Space →ₗ[ℝ] Space)
    (u : ∀ e : Space, ‖e‖ = 1 → 0 ≤ ⟪H e,e⟫)
    {e : Space} (n : ‖e‖ = 1) :
    ⟪H e,e⟫ ≤ ∑ i, ⟪H (frame i),frame i⟫ := by
  have p (v : Space) : 0 ≤ ⟪H v,v⟫ := by
    by_cases h : v = 0
    · simp [h]
    have m := norm_pos_iff.mpr h
    have t := u (‖v‖⁻¹ • v) (by simp [norm_smul,m.ne'])
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at t
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right t (by positivity)) (by positivity)
  have r : ∑ i, ⟪frame i,e⟫ * ⟪H e,frame i⟫ = ⟪H e,e⟫ := by
    have g := congrArg (fun y => ⟪H e,y⟫) (frame.sum_repr e)
    simpa only [inner_sum,real_inner_smul_right,OrthonormalBasis.repr_apply_apply] using g
  have m (i : Fin 3) :
      0 ≤ ⟪H (frame i),frame i⟫ - ⟪frame i,e⟫ * ⟪H (frame i),e⟫ -
          ⟪frame i,e⟫ * ⟪H e,frame i⟫ + ⟪frame i,e⟫^2*⟪H e,e⟫ := by
    have d := p (frame i - ⟪frame i,e⟫ • e)
    rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at d
    linarith
  have a : ∑ i, ⟪frame i,e⟫^2 = 1 := (axis_sum e).trans (by rw [n,one_pow])
  have d := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => m i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,a,
    Matched.expansion,r] at d
  linarith

theorem upper (u : (calibrated x).Physical q l P Rₘ C j S) (hl : 0 < l)
    {e : Space} (n : ‖e‖ = 1) :
    ⟪S e,e⟫ - thirdTrace S ≤ (4/5) * (P + thirdTrace S) := by
  let K := (2/5) * (P + thirdTrace S) - thirdTrace S
  let H := S + K • LinearMap.id
  have m (v : Space) (h : ‖v‖ = 1) : ⟪H v,v⟫ = ⟪S v,v⟫ + K := by
    simp [H,inner_add_left,real_inner_smul_left,h]
  have p (v : Space) (h : ‖v‖ = 1) : 0 ≤ ⟪H v,v⟫ := by
    rw [m _ h]
    dsimp only [K]
    linarith only [lower u hl h]
  have t := psd_trace H p n
  rw [m _ n,Finset.sum_congr rfl (fun i _ => m _ (frame.orthonormal.1 i)),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  unfold K thirdTrace at *
  linarith

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
