/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialPair
public import PlasmaLean.Design.CircularMovingGraphAngleTest

/-! # Infinitesimal rotations of a spherical momentum law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

open AngleTest

variable {ρ : Measure Space} {P : ℝ} {w : Space → ℝ}

/-- Composition of rotations about the same axis adds the signed angles. -/
theorem orbit_add (i : Fin 3) (x : Space) (s t : ℝ) :
    AngleTest.orbit i (AngleTest.orbit i x s) t = AngleTest.orbit i x (s + t) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [AngleTest.orbit,Bath.turn,Real.sin_add,Real.cos_add] <;> ring

/-- Zero rotation fixes each momentum. -/
theorem orbit_zero (i : Fin 3) (x : Space) : AngleTest.orbit i x 0 = x := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [AngleTest.orbit,Bath.turn]

/-- A coordinate rotation as an orthogonal automorphism. -/
def axisRotation (i : Fin 3) (s : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective (turnLinear s (i,true)) (by
    intro x
    refine ⟨AngleTest.orbit i x (-s), ?_⟩
    change AngleTest.orbit i (AngleTest.orbit i x (-s)) s = x
    rw [orbit_add, neg_add_cancel, orbit_zero])

/-- A rate depending only on momentum magnitude is rotation invariant. -/
def IsRadialWeight (w : Space → ℝ) : Prop :=
  ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ p, w (e p) = w p

/-- Integrals of a rotated observable are constant in the rotation angle. -/
theorem Spherical.orbit_integral (sph : Spherical ρ) (rad : IsRadialWeight w)
    (F : Space → ℝ) (i : Fin 3) (s : ℝ) :
    (∫ p, w p * F (AngleTest.orbit i p s) ∂ρ) = ∫ p, w p * F p ∂ρ := by
  let e := axisRotation i s
  rw [← (sph e).integral_comp e.toHomeomorph.measurableEmbedding (fun p => w p * F p)]
  simp_rw [rad e]
  rfl

/-- Differentiating a fixed-law orbit average gives zero. The radial weight may
be discontinuous. The compact range of momenta provides uniform domination. -/
theorem Spherical.generator [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (mw : Measurable w) (rad : IsRadialWeight w)
    {W : ℝ} (bw : ∀ x, ‖w x‖ ≤ W)
    {F : Space → ℝ} (c : Continuous F) (i : Fin 3) {G : Space → ℝ → ℝ}
    (cg : Continuous (Function.uncurry G))
    (d : ∀ p s, HasDerivAt (fun r => F (AngleTest.orbit i p r)) (G p s) s) :
    Integrable (fun p => w p * G p 0) ρ ∧ (∫ p, w p * G p 0 ∂ρ) = 0 := by
  have pw := (norm_nonneg _).trans (bw 0)
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) P).exists_bound_of_continuousOn
    c.continuousOn
  obtain ⟨A,a⟩ := ((isCompact_closedBall (0:Space) P).prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn cg.continuousOn
  have mf (s : ℝ) : Measurable (fun p => w p * F (AngleTest.orbit i p s)) :=
    mw.mul (c.comp (axisRotation i s).continuous).measurable
  have ig : Integrable (fun p => w p * F (AngleTest.orbit i p 0)) ρ := by
    refine Integrable.of_bound (mf 0).aestronglyMeasurable (W * C) ?_
    filter_upwards [supp] with p hp
    rw [orbit_zero, norm_mul]
    exact mul_le_mul (bw p) (b p (mem_closedBall_zero_iff.mpr hp)) (norm_nonneg _) pw
  have mg : Measurable (fun p => w p * G p 0) :=
    mw.mul (cg.comp (continuous_id.prodMk continuous_const)).measurable
  have bd : ∀ᵐ p ∂ρ, ∀ s ∈ Ioo (-1:ℝ) 1, ‖w p * G p s‖ ≤ W * A := by
    filter_upwards [supp] with p hp s hs
    rw [norm_mul]
    exact mul_le_mul (bw p) (a (p,s)
      ⟨mem_closedBall_zero_iff.mpr hp, Ioo_subset_Icc_self hs⟩) (norm_nonneg _) pw
  obtain ⟨ip,dh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s p => w p * F (AngleTest.orbit i p s)) (F' := fun s p => w p * G p s)
    (μ := ρ) (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun s => (mf s).aestronglyMeasurable) ig
    mg.aestronglyMeasurable bd (integrable_const (W * A))
    (Eventually.of_forall fun p s _ => (d p s).const_mul (w p))
  simp_rw [sph.orbit_integral rad F i] at dh
  exact ⟨ip, dh.unique (hasDerivAt_const (0:ℝ) _)⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
