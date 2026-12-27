/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestDeriv

/-! # Cancellation of lateral streaming inside the exact momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {f : Species.Momentum → ℝ} {F : ℝ × ℝ → ℝ}
    {φ a b : ℝ → ℝ → ℝ} {T : ℝ}

/-- Bounded relativistic speed and compact momentum test together give
integrability for every L¹ cell. -/
theorem streaming_integrable (d : Kinetic.Probe f) (u : Cell)
    (p : (ℝ × Space) →L[ℝ] ℝ) :
    Integrable (fun y => u y * (p (0,Kinetic.velocity y) * f y)) Species.μ := by
  choose B b using fun i => (d i).2.exists_bound_of_continuous (d i).1.continuous
  have c : Continuous f := continuous_prod_of_discrete_left.mpr fun i => (d i).1.continuous
  have j : Continuous (fun y => p (0,Kinetic.velocity y) * f y) :=
    (p.continuous.comp (continuous_const.prodMk Kinetic.velocity_cont)).mul c
  refine (L1.integrable_coeFn u).mul_bdd j.aestronglyMeasurable
    (c:=‖p‖ * ∑ i, |B i|) (ae_of_all _ fun y => ?_)
  have v : ‖((0:ℝ),Kinetic.velocity y)‖ ≤ 1 := by
    rw [Prod.norm_def,norm_zero]
    exact max_le zero_le_one (V_bound (masses_pos _) _)
  rw [norm_mul]
  exact mul_le_mul ((p.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) v))
    ((b y.1 y.2).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f:=fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))))
    (norm_nonneg _) (norm_nonneg _)

theorem streaming_pair (d : Kinetic.Probe f) (u : Cell) (p q : (ℝ × Space) →L[ℝ] ℝ)
    {c : ℝ} (e : ∀ x, p (0,x) + q (0,x) = c * x 2) :
    integralTest (fun y => p (0,Kinetic.velocity y) * f y) u +
      integralTest (fun y => q (0,Kinetic.velocity y) * f y) u =
      c * integralTest (fun y => Kinetic.velocity y 2 * f y) u := by
  unfold integralTest
  rw [← integral_add (streaming_integrable d u p) (streaming_integrable d u q),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_add,← add_mul,e]
  ring

theorem transport_pair (d : Kinetic.Probe f) (u : Cell)
    (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (c : ContDiff ℝ 1 F) (h : Line.Partials φ a b)
    (k : ∀ z, z.1 ∈ Icc 0 T → F z = φ z.1 z.2)
    {z : ℝ × ℝ} (l : z.1 ∈ Ioo 0 T) (v : Tangent) :
    -transport3 f e E B ν u (liftScalar F) (liftPoint (z,v)) +
      -transport3 f e E B ν u (liftScalar F) (liftPoint (z,-v)) =
      diskBump.normed volume v * (2 * -Kinetic.transport f e E B ν u
        (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2)) := by
  have p := liftScalar_pair c h k l v 1 0
  simp only [one_mul,PiLp.zero_apply,zero_mul,add_zero] at p
  have j := streaming_pair d u
    (fderiv ℝ (liftScalar F) (liftPoint (z,v))) (fderiv ℝ (liftScalar F) (liftPoint (z,-v)))
    (c:=diskBump.normed volume v * (2*b z.1 z.2)) (by
      intro x
      rw [liftScalar_pair c h k l v]
      ring)
  rw [transport3,transport3,Kinetic.transport,liftScalar_apply,liftScalar_apply,
    diskBump.normed_neg,k _ (Ioo_subset_Icc_self l)]
  linarith only [j,congrArg (integralTest f u * ·) p]

theorem transport_off (f : Species.Momentum → ℝ) (u : Cell)
    (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {v : Tangent} (d : 1 < ‖v‖) :
    transport3 f e E B ν u (liftScalar F) (liftPoint (z,v)) = 0 := by
  obtain ⟨a,b⟩ := liftScalar_off F z d
  simp [transport3,integralTest,a,b]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
