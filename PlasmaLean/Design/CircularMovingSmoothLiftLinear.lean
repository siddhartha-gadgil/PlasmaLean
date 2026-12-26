/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftJoint
public import PlasmaLean.Design.CircularMovingGraphExtension

/-! # Linearity, periodicity and radial support of the damped displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff


variable {b : ℝ → ℝ}

/-- Linear evaluation of the damped real displacement at any point of the box. -/
def dampedValue {s : ℕ} (hs : 4 ≤ s) (kb : HasCompactSupport b) (hb : b 0 = 1)
    (r : ℝ) (q : Plane) : ScalarModes →ₗ[ℝ] ℝ where
  toFun x := (damped s b x r q).re
  map_add' := by
    intro x y
    by_cases h : r = 0
    · simp only [h,damped_zero _ hb,Complex.ofReal_re]
      exact map_add (evaluate hs q) x y
    have e (z : ScalarModes) : ∀ᶠ n in atTop, damped s b z r q =
        collar (square n) (realCoeff (amplitude s z)) b r q :=
      (damped_truncated kb (realCoeff (amplitude s z)) h).mono fun _ he =>
        congrFun he.self_of_nhds q
    obtain ⟨n,eq,ex,ey⟩ := ((e (x+y)).and ((e x).and (e y))).exists
    simp only [eq,ex,ey,collar,facePoly,map_add,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,
      Complex.add_re]
  map_smul' := by
    intro c x
    by_cases h : r = 0
    · simp only [h,damped_zero _ hb,Complex.ofReal_re,RingHom.id_apply]
      exact map_smul (evaluate hs q) c x
    have e (z : ScalarModes) : ∀ᶠ n in atTop, damped s b z r q =
        collar (square n) (realCoeff (amplitude s z)) b r q :=
      (damped_truncated kb (realCoeff (amplitude s z)) h).mono fun _ he =>
        congrFun he.self_of_nhds q
    obtain ⟨n,eq,ex⟩ := ((e (c • x)).and (e x)).exists
    simp only [eq,ex,collar,facePoly,map_smul,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,
      ← Finset.smul_sum,Complex.smul_re,RingHom.id_apply]

theorem damped_periodic (s : ℕ) (x : ScalarModes) (b : ℝ → ℝ) (r : ℝ) :
    CoilControl.SmoothBoundary.Periodic (fun q => (damped s b x r q).re) := by
  constructor <;> intro u v <;>
    simp [damped,dampedSeries,faceWave,embedPoint,wave_a,wave_u]

theorem damped_vanish (s : ℕ) (x : ScalarModes) {ρ : ℝ} (pρ : 0 < ρ) (kb : HasCompactSupport b)
    (supp : Function.support b ⊆ ball 0 ρ) {r : ℝ} (hr : ρ ≤ |r|) (q : Plane) :
    damped s b x r q = 0 := by
  have ne : r ≠ 0 := abs_pos.mp (pρ.trans_le hr)
  obtain ⟨n,hn⟩ := (damped_truncated kb (realCoeff (amplitude s x)) ne).exists
  unfold damped
  rw [hn.self_of_nhds,collar_vanish _ _ supp hr]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
