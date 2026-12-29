/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedMultiplier

/-! # Control the cubic lift by the fourth moment and the magnetic trace -/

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

namespace Reduced

open Material WallVacuum FiniteLift

theorem density (i : CurvedFace) :
    ∃ v : Label, (∀ q, v q = i.area q * i.speed q) ∧
      (∀ q, 0 < v q) ∧ FiniteLift.Regular v ∧ FiniteLift.Regular (v⁻¹) := by
  let v : Label := fun q => i.area q * i.speed q
  have p (q) : 0 < v q :=
    mul_pos (jac_positive i.toClockFace q) (i.pos.trans_le (i.le q))
  have s : Periodic i.speed := by
    constructor
    · intro x y
      simpa using clock_periods i.vel (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using clock_periods i.vel (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  have c : ContDiff ℝ ∞ v := i.area_smooth.mul i.an.contDiff
  have d := c.inv (fun q => (p q).ne')
  refine ⟨v,fun _ => rfl,p,regular_of_smooth c ?_,regular_of_smooth d ?_⟩
  all_goals
    constructor <;> intro x y <;>
      simp [v,i.area_periodic.first,i.area_periodic.second,s.first,s.second]

theorem trace_bound (i : CurvedFace) :
    ∃ A ≥ (0:ℝ), ∀ f : Label, FiniteLift.Regular f →
      ∀ S, modeMass S (loadCoeff f) ≤ A * i.loadHalf f := by
  obtain ⟨v,e,p,cv,ca⟩ := density i
  refine ⟨4 * size 1 (v⁻¹)^2,by positivity,?_⟩
  intro f hf S
  let w : Label := fun q => i.area q * f q * i.speed q
  have t : w = v*f := by
    funext q
    simp only [w,Pi.mul_apply,e]
    ring
  have d : v⁻¹*w = f := by
    rw [t]
    funext q
    simp only [Pi.mul_apply,Pi.inv_apply]
    exact inv_mul_cancel_left₀ (p q).ne' _
  have c : Continuous w := t.symm ▸ cv.continuous.mul hf.continuous
  have b (q) : ‖w q‖ ≤ size 1 v * size 1 f := by
    rw [t,Pi.mul_apply,norm_mul]
    exact mul_le_mul (cv.value q) (hf.value q) (norm_nonneg _) (size_nonneg ..)
  have u := multiplier S ca c b (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (i.loadHalf_nonneg f))
    (i.loadFourier (hf.smooth.of_le (by norm_num)) hf.periodic).1
  rw [d] at u
  exact u.trans_eq (by ring)

theorem fourth (i : CurvedFace) :
    ∃ A ≥ (0:ℝ), ∀ f : Label, FiniteLift.Regular f →
      size 1 f ^ 3 ≤ A * size 4 f * i.loadHalf f := by
  obtain ⟨B,p,t⟩ := trace_bound i
  refine ⟨72*B,by positivity,?_⟩
  intro f hf
  have d := mul_nonneg p (i.loadHalf_nonneg f)
  apply le_of_tendsto ((hf.summable (by norm_num : 1 ≤ 7)).hasSum.pow 3)
  filter_upwards with S
  simp only [pow_one]
  refine (split_estimate S f d (t f hf)).trans ?_
  have b := (hf.summable (by norm_num : 4 ≤ 7)).sum_le_tsum S (fun _ _ => summand_nonneg ..)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (by norm_num : (0:ℝ) ≤ 72)) d).trans_eq (by unfold FiniteLift.size; ring)

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
