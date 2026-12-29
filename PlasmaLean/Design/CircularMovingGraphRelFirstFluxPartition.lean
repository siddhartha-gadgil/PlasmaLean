/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSlab

/-! # A smooth finite decomposition into cells of small velocity diameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {V : Space → Space} {R ε : ℝ}

structure Covering (V : Space → Space) (R ε : ℝ) where
  j : Finset Space
  ψ : Space → Space → ℝ
  smooth : ∀ v, ContDiff ℝ ∞ (ψ v)
  pos : ∀ v p, 0 ≤ ψ v p
  close : ∀ v p, ψ v p ≠ 0 → ‖V p - v‖ ≤ ε
  sum : ∀ p ∈ closedBall (0:Space) R, ∑ v ∈ j, ψ v p = 1

theorem bumps (c : ContDiff ℝ ∞ V) (h : 0 < ε) (j : Finset Space) :
    ∃ ψ : Space → Space → ℝ, (∀ v, ContDiff ℝ ∞ (ψ v)) ∧
      (∀ v p, 0 ≤ ψ v p) ∧ (∀ v p, ψ v p ≠ 0 → ‖V p - v‖ ≤ ε) ∧
      ∀ p, (∃ v ∈ j, V p ∈ ball v (ε/2)) → ∑ v ∈ j, ψ v p = 1 := by
  classical
  induction j using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0,fun _ => contDiff_const,fun _ _ => le_rfl,
      fun _ _ e => False.elim (e rfl),fun _ e => by simp at e⟩
  | @insert a j ha ih =>
    obtain ⟨ψ,l,n,b,m⟩ := ih
    let g : ContDiffBump a := ⟨ε/2,ε,half_pos h,half_lt_self h⟩
    let f : Space → ℝ := fun p => g (V p)
    have d : ContDiff ℝ ∞ f := g.contDiff.comp c
    let w := fun v => if v = a then f else fun p => (1-f p)*ψ v p
    refine ⟨w,?_,?_,?_,?_⟩
    · intro v
      unfold w
      split
      · exact d
      exact (contDiff_const.sub d).mul (l v)
    · intro v p
      unfold w
      split
      · exact g.nonneg
      exact mul_nonneg (sub_nonneg.mpr g.le_one) (n _ _)
    · intro v p
      by_cases e : v = a
      · subst v
        intro r
        simp only [w,ite_eq_left rfl] at r
        rw [← dist_eq_norm]
        exact le_of_not_ge (fun i => r (g.zero_of_le_dist i))
      simp only [w,ite_eq_right e]
      exact fun r => b _ _ (right_ne_zero_of_mul r)
    intro p r
    have k : (∑ v ∈ j, w v p) = (1-f p) * ∑ v ∈ j, ψ v p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      simp only [w,ite_eq_right (show v ≠ a from fun y => ha (y ▸ hv))]
    rw [Finset.sum_insert ha,k]
    have g₀ : w a = f := ite_eq_left rfl
    rw [g₀]
    obtain ⟨v,hv,hp⟩ := r
    rcases Finset.mem_insert.mp hv with e | z
    · subst v
      have i : f p = 1 := g.one_of_mem_closedBall (ball_subset_closedBall hp)
      rw [i,sub_self,zero_mul,add_zero]
    rw [m p ⟨v,z,hp⟩,mul_one,add_sub_cancel]

theorem covering (c : ContDiff ℝ ∞ V) (R : ℝ) (h : 0 < ε) :
    Nonempty (Covering V R ε) := by
  have l := (isCompact_closedBall (0:Space) R).image c.continuous
  obtain ⟨j,z⟩ := l.elim_finite_subcover (fun v => ball v (ε/2)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos h)⟩)
  obtain ⟨ψ,s,n,b,m⟩ := bumps c h j
  refine ⟨⟨j,ψ,s,n,b,fun p hp => m p ?_⟩⟩
  obtain ⟨v,hv,i⟩ := mem_iUnion₂.mp (z (mem_image_of_mem V hp))
  exact ⟨v,hv,i⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
