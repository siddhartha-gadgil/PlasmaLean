/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteTransport

/-! # Closed moments before and after the exact deformation -/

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

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

theorem push_pair (md : MeasurableSet D) (c : ContDiff ℝ 1 Φ)
    (d : ContDiff ℝ 1 Φ.symm) (B F : Space → Space) :
    (∫ x in Φ '' D, ⟪pushField Φ B x,F x⟫) =
      ∫ x in D, ⟪B x,(fderiv ℝ Φ x).adjoint (F (Φ x))⟫ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md
    (fun x _ => (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    Φ.injective.injOn]
  apply setIntegral_congr_fun md
  intro x hx
  dsimp only
  rw [smul_eq_mul,← real_inner_smul_left,push_law B (fun y _ => homeo_nz Φ c d y) x hx,
    ContinuousLinearMap.adjoint_inner_right]

/-- Admissibility is intrinsic to the deformed region. The increments
annihilate all closed tests there including those with nonzero periods. -/
theorem NullFlux.push (h : NullFlux D X) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 Φ) (d : ContDiff ℝ 2 Φ.symm) :
    NullFlux (Φ '' D) (pushField Φ X) := by
  have a : ContDiff ℝ 1 Φ := c.of_le (by norm_num)
  have b : ContDiff ℝ 1 Φ.symm := d.of_le (by norm_num)
  refine ⟨transport_mem cp md a b h.mem,?_⟩
  intro F f
  rw [push_pair md a b]
  rw [← Φ.image_closure] at f
  exact h.test _ (f.pull c)

theorem NullFlux.pull (h : NullFlux (Φ '' D) X)
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 Φ) (d : ContDiff ℝ 2 Φ.symm) :
    NullFlux D (pushField Φ.symm X) := by
  have p : IsCompact (closure (Φ '' D)) := by
    rw [← Φ.image_closure]
    exact cp.image Φ.continuous
  have u := h.push p (Φ.measurableEmbedding.measurableSet_image' md) d c
  rw [Φ.image_symm,Φ.injective.preimage_image] at u
  exact u

theorem NullFlux.same (u : NullFlux D X)
    (cp : IsCompact (closure D)) (b : MemLp B 2 (volume.restrict D)) :
    Same D B (B+X) := by
  intro A t
  have y := (t.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  simp only [Pi.add_apply,inner_add_left]
  rw [integral_add (pair_int b y) (pair_int u.mem y),u.test _ t,add_zero]

theorem null_difference (cp : IsCompact (closure D)) (b : MemLp B 2 (volume.restrict D))
    (x : MemLp X 2 (volume.restrict D)) (e : Same D B X) : NullFlux D (X-B) := by
  refine ⟨x.sub b,?_⟩
  intro A t
  have y := (t.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  simp only [Pi.sub_apply,inner_sub_left]
  rw [integral_sub (pair_int x y) (pair_int b y),e A t,sub_self]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
