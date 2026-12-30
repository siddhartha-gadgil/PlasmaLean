/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleBounds

/-! # Independent estimates on values and derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

/-- The value and the first derivative, bounded independently at the test point. -/
structure Cap (g : Space → ℝ) (p : Space) (A B : ℝ) : Prop where
  diff : DifferentiableAt ℝ g p
  val : |g p| ≤ A
  slope : ‖fderiv ℝ g p‖ ≤ B

variable {g h : Space → ℝ} {A B C E : ℝ}

theorem Cap.const (p : Space) {u : ℝ} (b : |u| ≤ A) :
    Cap (fun _ => u) p A 0 :=
  ⟨differentiableAt_const _,b,by simp⟩

theorem Cap.mul (i : Cap g p A B) (j : Cap h p C E) :
    Cap (fun q => g q * h q) p (A*C) (A*E+C*B) := by
  refine ⟨i.diff.mul j.diff,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul i.val j.val (abs_nonneg _) ((abs_nonneg _).trans i.val)
  rw [fderiv_fun_mul i.diff j.diff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul i.val j.slope (norm_nonneg _) ((abs_nonneg _).trans i.val))
    (mul_le_mul j.val i.slope (norm_nonneg _) ((abs_nonneg _).trans j.val))

theorem Cap.weaken (i : Cap g p A B) (j : A ≤ C) (k : B ≤ E) : Cap g p C E :=
  ⟨i.diff,i.val.trans j,i.slope.trans k⟩

def envelope (r M N v t : ℝ) := (if v ≤ r then M else N) * Real.exp (-t)

theorem response (h : Approximation r R M N ε f)
    {x y z : Space → ℝ} (a : DifferentiableAt ℝ x p) (b : DifferentiableAt ℝ y p)
    (c : DifferentiableAt ℝ z p)
    (e : x p ∈ Icc (0:ℝ) R) (g : 0 ≤ y p) (i : z p ∈ Icc (-1:ℝ) 1)
    (j : ‖fderiv ℝ x p‖ ≤ A) (k : ‖fderiv ℝ y p‖ ≤ B) (l : ‖fderiv ℝ z p‖ ≤ C) :
    Cap (fun q => f (x q) (y q) (z q)) p (envelope r M N (x p) (y p))
      ((A+B+C)*envelope r M N (x p) (y p)) := by
  obtain ⟨s,u,v,w⟩ := h.decay _ e _ g _ i
  refine ⟨(h.smooth.differentiable (by simp) _).comp p (a.prodMk (b.prodMk c)),s,?_⟩
  exact (response_bound h a b c u v w).trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add j k) l) ((abs_nonneg _).trans s))

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
