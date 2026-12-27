/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveLocalized

/-! # Compactification at large momentum of a joint spacetime multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

def location : Domain →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.fst ℝ ℝ Point).prod
    ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point))

def outer (B : ℝ) (ψ : ℝ × Space → ℝ) (z : Domain) := ψ (location z) * (1 - χ B z.2.2)

variable {B : ℝ} {ψ : ℝ × Space → ℝ} {z : Domain}

theorem outer_test (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) :
    Outer (outer B ψ) := by
  refine ⟨(d.comp location.contDiff).mul
    (contDiff_const.sub ((smooth l).comp proj.contDiff)),?_,?_⟩
  · let i := fun u : (ℝ × Space) × Space => (u.1.1,u.1.2,u.2)
    have ci : Continuous i := by unfold i; fun_prop
    have j : IsCompact (tsupport ψ) := k
    apply HasCompactSupport.of_support_subset_isCompact
      ((j.prod (isCompact_closedBall (0:Space) (2*B))).image ci)
    intro y h
    have n : ψ (location y) * (1 - χ B y.2.2) ≠ 0 := h
    refine ⟨(location y,y.2.2),⟨subset_tsupport _ (left_ne_zero_of_mul n),?_⟩,rfl⟩
    change y.2.2 ∈ closedBall (0:Space) (2*B)
    rw [mem_closedBall,dist_zero_right]
    by_contra! p
    rw [identity l p.le,sub_self,mul_zero] at n
    exact n rfl
  · intro z y p
    change ψ (location z) * (1 - χ B y) = ψ (location z) * (1 - χ B z.2.2)
    rw [χ,χ,p]

theorem outer_nonneg (B : ℝ) (h : 0 ≤ ψ (location z)) : 0 ≤ outer B ψ z :=
  mul_nonneg h (sub_nonneg.mpr (range B _).2)

theorem outer_eq (l : 0 < B) (ψ : ℝ × Space → ℝ) (u : ‖z.2.2‖ ≤ B) :
    outer B ψ z = ψ (z.1,z.2.1) := by
  rw [outer,vanish l u,sub_zero,mul_one]
  rfl

theorem outer_derivative (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (u : ‖z.2.2‖ < B) :
    fderiv ℝ (outer B ψ) z = (fderiv ℝ ψ (location z)).comp location := by
  have e : outer B ψ =ᶠ[𝓝 z] ψ ∘ location := by
    have v : ‖proj z‖ < B := u
    filter_upwards [proj.continuous.norm.continuousAt.eventually (gt_mem_nhds v)] with x h
    exact outer_eq l ψ (le_of_lt h)
  rw [e.fderiv_eq]
  exact (((d.differentiable (by simp) _).hasFDerivAt).comp z location.hasFDerivAt).fderiv

theorem outer_grad (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (u : ‖z.2.2‖ < B) :
    grad (outer B ψ) z = 0 := by
  rw [grad,outer_derivative l d u]
  ext p
  change fderiv ℝ ψ (location z) 0 = 0
  exact map_zero _

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
