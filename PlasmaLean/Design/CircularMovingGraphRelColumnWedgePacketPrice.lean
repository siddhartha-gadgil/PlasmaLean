/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketPrincipal

/-! # The transverse mass balance and the field peak -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T t A B : ℝ} {K : Set Space} {f : Cone.Box}
  {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem wedge_mass (w : f.Wedge T) (a : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), f.mass t ≤ (2*T)*f.peak t := by
  filter_upwards [w,f.wedge_bound w,ae_restrict_mem measurableSet_Icc] with t v i h
  let g := (Icc (-T) T).indicator (fun _ => f.peak t)
  have b : Integrable g := (integrable_indicator_iff measurableSet_Icc).2 (integrable_const _)
  refine (integral_mono_ae i.1 b ?_).trans_eq ?_
  · filter_upwards [v,f.peak_upper t] with z j u
    by_cases l : z ∈ Icc (-T) T
    · rwa [show g z = f.peak t from indicator_of_mem l _]
    have m := j (h.2.trans_lt (lt_of_not_ge (fun y => l (abs_le.mp y))))
    have n : f.column t z = 0 :=
      integral_eq_zero_of_ae (m.mono fun x e => by simp [e])
    rw [n,show g z = 0 from indicator_of_notMem l _]
  · unfold g
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc,max_eq_left (by linarith)]
    ring

theorem sample_restrict (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (z : tsupport (spatial ρ χ) ⊆ K) (f : Cone.Box) (t : ℝ) :
    (∫ x in K, spatial ρ χ x * gap f (t,x)) = sample f ρ χ t := by
  rw [← (localized_integral c k f t).2]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have g : spatial ρ χ x = 0 := by_contra fun y => hx (z (subset_tsupport _ y))
  rw [g,zero_mul]

theorem transverse_bound (j : Integrable (f.column t)) (K : Set Space) :
    (∫ x in K, transverse f t x) ≤ f.mass t :=
  (setIntegral_le_integral (horizontal j).1 (ae_of_all _ (spatial_pos f t))).trans_eq
    (horizontal j).2

def spatialRow (θ ξ ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ)
    (u v f : Cone.Box) (A B t : ℝ) (x : Space) :=
  -ξ t * (spatial ρ χ x * gap u (t,x)) + A*θ t * transverse v t x +
    B*θ t * transverse f t x

def timeRow (θ ξ ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ)
    (u v f : Cone.Box) (A B t : ℝ) :=
  -ξ t * sample u ρ χ t + A*θ t*v.mass t + B*θ t*f.mass t

theorem spatial_price {u v : Cone.Box} (a : TimeTest T θ ξ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (z : tsupport (spatial ρ χ) ⊆ K) (p : 0 ≤ A) (q : 0 ≤ B)
    (iv : Integrable (v.column t)) (ih : Integrable (f.column t)) :
    IntegrableOn (spatialRow θ ξ ρ χ u v f A B t) K ∧
      (∫ x in K, spatialRow θ ξ ρ χ u v f A B t x) ≤ timeRow θ ξ ρ χ u v f A B t := by
  have a₁ := ((localized_integral c k u t).1.const_mul (-ξ t)).integrableOn (s := K)
  have a₂ := ((horizontal iv).1.const_mul (A*θ t)).integrableOn (s := K)
  have a₃ := ((horizontal ih).1.const_mul (B*θ t)).integrableOn (s := K)
  refine ⟨(a₁.add a₂).add a₃,?_⟩
  unfold spatialRow timeRow
  have i : IntegrableOn (fun x => -ξ t * (spatial ρ χ x * gap u (t,x)) +
      A*θ t * transverse v t x) K := a₁.add a₂
  rw [integral_add i a₃,integral_add a₁ a₂,
    integral_const_mul,integral_const_mul,integral_const_mul,sample_restrict c k z]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (transverse_bound iv K)
    (mul_nonneg p (a.nonneg _))))
    (mul_le_mul_of_nonneg_left (transverse_bound ih K) (mul_nonneg q (a.nonneg _)))

theorem time_price {u v : Cone.Box} (a : TimeTest T θ ξ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (wu : u.Wedge T) (wv : v.Wedge T) (wf : f.Wedge T) (A B : ℝ) :
    IntegrableOn (timeRow θ ξ ρ χ u v f A B) (Icc 0 T) := by
  exact ((IntegrableOn.continuousOn_mul a.cont.neg.continuousOn
    (sample_int c k wu) isCompact_Icc).add
      (IntegrableOn.continuousOn_mul (continuous_const.mul a.smooth.continuous).continuousOn
        (v.mass_integrable wv) isCompact_Icc)).add
    (IntegrableOn.continuousOn_mul (continuous_const.mul a.smooth.continuous).continuousOn
      (f.mass_integrable wf) isCompact_Icc)

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
