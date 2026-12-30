/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCollarBound

/-! # Angular Fourier coefficients of the normal extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology MeasureTheory Real Metric Fields
open CoilControl CoilControl.Newton Frequency CurvedFace
open scoped ContDiff FourierTransform SchwartzMap
namespace LiftAudit.Collar
theorem slice {s : ℕ} (hs : 4 ≤ s) {b : ℝ → ℝ} (c : ContDiff ℝ ∞ b)
    (k : HasCompactSupport b) (x : ScalarModes) (t : ℝ) (j : FaceMode) :
    loadCoeff (fun q => (damped s b x t q).re) j = series s b x j t := by
  obtain ⟨M,hM⟩ := k.exists_bound_of_continuous c.continuous
  let w := fun i : FaceMode => b (R i 0 * t)
  have sym (i : FaceMode) : w (-i) = w i := by simp [w,R]
  let z := fun i : FaceMode => w i * x i
  have p : 0 < (2 : ENNReal).toReal := by norm_num
  have l : Memℓp z 2 := by
    apply (memℓp_gen_iff p).mpr
    apply (Memℓp.summable p (M • x).2).of_nonneg_of_le (fun _ => by positivity)
    intro i
    change ‖w i * x i‖ ^ _ ≤ ‖M * x i‖ ^ _
    rw [norm_mul,norm_mul]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self M)) (norm_nonneg _)) p.le
  let y : ScalarModes := ⟨z,l⟩
  have a (i) : realCoeff (amplitude s y) i = series s b x i t := by
    change realCoeff (fun h => w h * x h / R h 0 ^ s) i =
      (w i : ℂ) * realCoeff (fun h => x h / R h 0 ^ s) i
    apply Complex.ext <;> simp [realCoeff_apply,sym] <;> ring
  have eq : (fun q => (damped s b x t q).re) = synthesis s y := by
    funext q
    have val : (synthesis s y q : ℂ) = damped s b x t q := by
      rw [synthesis_complex]
      apply tsum_congr
      intro i
      rw [harmonicTerm,a]
      rfl
    rw [← val,Complex.ofReal_re]
  rw [eq,loadCoeff_synthesis hs,a]

/-- The estimate uses the Fourier coefficients of each actual slice,
including the central trace, and the ordinary real-line Fourier transform
in the normal variable. -/
theorem half_order {s : ℕ} (hs : 4 ≤ s) {b : ℝ → ℝ}
    (c : ContDiff ℝ ∞ b) (k : HasCompactSupport b) :
    ∃ C > (0:ℝ), ∀ x, Bound s (fun j t => loadCoeff
      (fun q => (damped s b x t q).re) j) (C * ‖x‖^2) := by
  obtain ⟨C,p,h⟩ := bounded hs c k
  exact ⟨C,p,fun x => by simp_rw [slice hs c k]; exact h x⟩

end LiftAudit.Collar

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
