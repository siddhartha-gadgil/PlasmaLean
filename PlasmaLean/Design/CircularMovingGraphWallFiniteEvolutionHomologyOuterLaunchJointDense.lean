/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointOrbit

/-! # Order-one distributions are determined by signed waves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



namespace OrderOne
variable {l : (Plane → ℝ) → ℝ}

theorem zero_close (a : OrderOne l) {h : Plane → ℝ} (c : ContDiff ℝ 2 h) (p : Periodic h)
    (app : ∀ ε > (0:ℝ), ∃ g, ContDiff ℝ 2 g ∧ Periodic g ∧ l g = 0 ∧ Close h g ε) :
    l h = 0 := by
  obtain ⟨B,b,k⟩ := a.bound
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε pe
  let δ := ε / (B+1)
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨g,v,w,x,y⟩ := app δ d
  have j := k (h-g) (c.sub v) (per_sub p w) δ d.le fun z => by
    rw [fderiv_sub (c.differentiable (by norm_num) z) (v.differentiable (by norm_num) z)]
    exact y z
  have m := a.add (h-g) g (c.sub v) (per_sub p w) v w
  rw [sub_add_cancel,x,add_zero] at m
  rw [m,zero_add]
  exact j.trans (by nlinarith [show δ*(B+1) = ε from div_mul_cancel₀ _ (by positivity)])

theorem zero_poly (a : OrderOne l) (w : ∀ k, l (probe k) = 0)
    {S : Finset FaceMode} (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) :
    l (realPoly S z) = 0 := by
  have e : realPoly S z = ∑ k ∈ S, z k • probe k := by
    funext q
    simp only [realPoly_signed sym,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,probe]
  have j (T : Finset FaceMode) : ContDiff ℝ 2 (∑ k ∈ T, z k • probe k) ∧
      Periodic (∑ k ∈ T, z k • probe k) ∧ l (∑ k ∈ T, z k • probe k) = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have p : Periodic (0 : Plane → ℝ) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      exact ⟨contDiff_const,p,by simpa using a.smul 0 _ contDiff_const p⟩
    | @insert k T hk ih =>
      rw [Finset.sum_insert hk]
      obtain ⟨ch,ph,eq⟩ := ih
      have c : ContDiff ℝ 2 (z k • probe k) := contDiff_const.smul (probe_smooth _)
      have p := per_smul (probe_periodic k) (z k)
      refine ⟨c.add ch,?_,?_⟩
      · constructor <;> intro x y <;> simp only [Pi.add_apply,p.first,p.second,ph.first,ph.second]
      rw [a.add _ _ c p ch ph,a.smul _ _ (probe_smooth k) (probe_periodic k),eq,w,mul_zero,add_zero]
  rw [e]
  exact (j S).2.2

theorem zero (a : OrderOne l) (w : ∀ k, l (probe k) = 0)
    {h : Plane → ℝ} (ch : ContDiff ℝ 2 h) (ph : Periodic h) : l h = 0 := by
  apply a.zero_close ch ph
  intro ε p
  obtain ⟨g,cg,pg,v⟩ := approximate ch ph ε p
  refine ⟨g,cg.of_le (by simp),pg,?_,v⟩
  obtain ⟨x,rfl⟩ := synthesis_inversion (s:=6) (by norm_num) cg.continuous pg
    (realLoad_summable 6 cg pg)
  apply a.zero_close (cg.of_le (by simp)) pg
  intro δ q
  obtain ⟨n,c⟩ := truncation_close x q
  refine ⟨_,synthesis_smooth (m:=2) (s:=6) (by norm_num) _,synthesis_periodic _,?_,c⟩
  rw [partial_eq]
  exact a.zero_poly w (square_symm _) _


theorem represent (a : OrderOne l) {f : Plane → ℝ} (c : Continuous f)
    (w : ∀ k, realLoad f k = l (probe k)) {h : Plane → ℝ} (ch : ContDiff ℝ 2 h)
    (ph : Periodic h) : l h = ∫ z, f z * h z ∂cellMeasure := by
  let D := fun g => l g - ∫ z, f z * g z ∂cellMeasure
  have d : OrderOne D := by
    refine ⟨?_,?_,?_⟩
    · intro h j a₁ b₁ a₂ b₂
      simp only [D,a.add _ _ a₁ b₁ a₂ b₂,Pi.add_apply,mul_add]
      rw [integral_add (f:=fun z => f z * h z) (g:=fun z => f z * j z)
        (cell_integrable (c.mul a₁.continuous))
        (cell_integrable (c.mul a₂.continuous))]
      ring
    · intro r g s t
      simp only [D,a.smul _ _ s t,Pi.smul_apply,smul_eq_mul,
        mul_left_comm (f _) r,integral_const_mul,mul_sub]
    obtain ⟨B,b,k⟩ := a.bound
    let A := ∫ z, ‖f z‖ ∂cellMeasure
    have p : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨B+A,by positivity,fun g s t R r w => ?_⟩
    rw [add_mul]
    apply (norm_sub_le _ _).trans
    refine add_le_add (k _ s t _ r w) ?_
    unfold A
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((cell_integrable c.norm).mul_const _)
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (w z).1 (norm_nonneg _)
  apply sub_eq_zero.mp
  apply d.zero _ ch ph
  intro k
  unfold D
  simp_rw [mul_comm (f _)]
  rw [probe_pair k c,w,sub_self]

end OrderOne

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
