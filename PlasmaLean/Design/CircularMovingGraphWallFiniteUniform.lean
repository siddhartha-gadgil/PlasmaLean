/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteJacobian

/-! # Common constants on an entire side of a pressure interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

/-- A single chart size controls both derivatives and displacements. -/
def Size (V : Space → Space) (h : ℝ) :=
  ∀ x, ‖V x‖ ≤ h ∧ ‖fderiv ℝ V x‖ ≤ h

def Uniform (D : Set Space) (B : Space → Space) (p K : ℝ) :=
  ∀ {V h}, ContDiff ℝ 2 V → Size V h → h ≤ 1 → ∀ x ∈ D, Bounds V B p h K x

/-- The same constants work for every chart and all reference fluxes
and masses on a fixed side. -/
theorem uniform (s : Side D B) (p : ℝ) : ∀ᶠ K in atTop, Uniform D B p K := by
  obtain ⟨L,a,l⟩ := distortion
  obtain ⟨Ω,op,i,cb⟩ := s.ext
  obtain ⟨T,t⟩ := s.cp.exists_bound_of_continuousOn s.cont
  obtain ⟨R,r⟩ := s.cp.exists_bound_of_continuousOn ((cb.continuousOn_fderiv_of_isOpen op
    le_rfl).mono i)
  have c : ContinuousOn (fun y => 2*total B p y) (closure D) :=
    continuousOn_const.mul (((s.cont.inner s.cont).div_const _).add continuousOn_const)
  obtain ⟨P,w⟩ := s.cp.exists_bound_of_continuousOn c
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop |R|,
    eventually_ge_atTop (|T|+L*|T|+|R|),eventually_ge_atTop (L*|T|),
    eventually_ge_atTop (|P| * L)] with K b d f g j
  intro V h cv z h₁ x hx
  have e := (norm_nonneg _).trans (z x).1
  obtain ⟨x₁,x₂,x₃,x₄⟩ := l h₁ (z x).2
  have y := (t x (subset_closure hx)).trans (le_abs_self T)
  have u := (r x (subset_closure hx)).trans (le_abs_self R)
  have m : ‖fderiv ℝ B x (V x)‖ ≤ |R| * h :=
    ((fderiv ℝ B x).le_opNorm _).trans (mul_le_mul u (z x).1 (norm_nonneg _) (abs_nonneg _))
  refine ⟨(z x).2,m.trans (mul_le_mul_of_nonneg_right d e),?_,
    x₄.trans (mul_le_mul_of_nonneg_right b e),?_,?_⟩
  · have eq := transport_eq (cv.differentiable (by norm_num) x)
      ((cb.contDiffAt (op.mem_nhds (i (subset_closure hx)))).differentiableAt one_ne_zero)
      (s.div x hx)
    have q := norm_sub_le (transport V B x) (fderiv ℝ B x (V x))
    rw [sub_eq_of_eq_add eq] at q
    have o : ‖transport V B x‖ ≤ h*|T| + L*h*|T| := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (((fderiv ℝ V x).le_opNorm _).trans
        (mul_le_mul (z x).2 y (norm_nonneg _) e)) (mul_le_mul x₁ y (norm_nonneg _) (by positivity))
    linarith only [q,o,m,mul_le_mul_of_nonneg_right f e]
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul x₃ y (norm_nonneg _) (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg h)])
  rw [abs_mul]
  have v : |2*total B p x| ≤ |P| := by simpa using (w x (subset_closure hx)).trans (le_abs_self _)
  exact (mul_le_mul v x₂ (abs_nonneg _) (abs_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_right j (pow_nonneg e 3)])

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
