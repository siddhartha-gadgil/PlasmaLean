/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedCurrent
public import PlasmaLean.Design.CircularMovingGraphLocalPoisson

/-! # Local recovery from a scalar Green identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {u b : Space → ℝ}

/-- A twice differentiable extension of the volume source yields a twice
differentiable representative up to the face. -/
theorem recover_local_two {S Ω : Set Space} (cp : IsCompact S) (op : IsOpen Ω)
    (inc : S ⊆ Ω) (mu : MeasurableSet U)
    (l : LocallyIntegrable (U.indicator (Ω.indicator u)) volume)
    (c : ContDiff ℝ 3 b) (k : HasCompactSupport b)
    (d : ContDiff ℝ 2 (U.indicator (fieldDiv (gradient b))))
    (kd : HasCompactSupport (U.indicator (fieldDiv (gradient b))))
    (eq : ∀ φ : Space → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in U, u x * fieldDiv (gradient φ) x) =
        (∫ x in U, b x * fieldDiv (gradient φ) x) -
        (∫ x in U, φ x * fieldDiv (gradient b) x)) :
    ∃ W : Space → ℝ, ContDiff ℝ 2 W ∧ ∀ᵐ x ∂volume.restrict U, x ∈ S → W x = u x := by
  let f := -(U.indicator (fieldDiv (gradient b)))
  let w := U.indicator (Ω.indicator u) - U.indicator b
  have lb : LocallyIntegrable (U.indicator b) volume :=
    (c.continuous.integrable_of_hasCompactSupport k).indicator mu |>.locallyIntegrable
  have lw : LocallyIntegrable w volume := l.sub lb
  have cf : ContDiff ℝ 2 f := d.neg
  have kf : HasCompactSupport f := kd.neg
  have h : WeakPoisson Ω w f := by
    intro φ cφ kφ sub
    have cg : ContDiff ℝ 1 (gradient φ) := (gradient_test (cφ.of_le (by norm_num))).1
    have g := continuous_fieldDiv cg
    have kg : HasCompactSupport (gradient φ) := kφ.of_isClosed_subset
      (isClosed_tsupport _) (grad_test_support fun _ h => h)
    have kv := div_support kg
    have i (a : Space → ℝ) (m : LocallyIntegrable a volume) :
        Integrable (fun x => a x * fieldDiv (gradient φ) x) :=
      m.integrable_smul_right_of_hasCompactSupport g kv
    have j (a p : Space → ℝ) : (∫ x, U.indicator a x * p x) =
        ∫ x in U, a x * p x := by
      rw [← integral_indicator mu]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U <;> simp [hx]
    have loc : (∫ x in U, Ω.indicator u x * fieldDiv (gradient φ) x) =
        ∫ x in U, u x * fieldDiv (gradient φ) x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases m : x ∈ Ω
      · rw [indicator_of_mem m]
      have z := fieldDiv_vanish (isClosed_tsupport (gradient φ))
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx : ∀ y, y ∉ tsupport (gradient φ) → gradient φ y = 0)
        x (fun h => m (sub (grad_test_support (fun _ h => h) h)))
      rw [z,mul_zero,mul_zero]
    simp only [w,f,Pi.sub_apply,Pi.neg_apply,sub_mul,neg_mul]
    rw [integral_sub (i _ l) (i _ lb),integral_neg,j,j,j,loc,eq φ cφ kφ sub]
    simp_rw [mul_comm (fieldDiv (gradient b) _) _]
    ring
  obtain ⟨v,cv,a⟩ := h.compact_two lw cf kf cp op inc
  refine ⟨fun x => v x + b x,cv.add (c.of_le (by norm_num)),?_⟩
  filter_upwards [ae_restrict_of_ae a,ae_restrict_mem mu] with x hx m
  intro s
  rw [← hx s]
  simp [w,m,inc s]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
