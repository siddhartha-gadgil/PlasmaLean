/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCollarFourier
public import PlasmaLean.Design.CircularMovingComplexLoads

/-! # The half-order extension bound on the dual cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology MeasureTheory Real Metric Fields
open CoilControl CoilControl.Newton Frequency CurvedFace
open scoped ContDiff FourierTransform SchwartzMap
namespace LiftAudit.Collar
/-- The angular Fourier amplitudes as functions of normal distance. -/
def series (s : ℕ) (b : ℝ → ℝ) (x : ScalarModes) (k : FaceMode) : ℝ → ℂ :=
  stretch b (R k 0) (realCoeff (amplitude s x) k)

/-- The squared Sobolev norm in the product coordinates is a sum of
integrals over the normal frequency. -/
def Bound (s : ℕ) (a : FaceMode → ℝ → ℂ) (C : ℝ) :=
  (∀ k, Integrable (cost s (R k 0) (a k))) ∧
  let mass := fun k => ∫ ξ, cost s (R k 0) (a k) ξ
  Summable mass ∧ (∑' k, mass k) ≤ C

theorem bounded {s : ℕ} (hs : 4 ≤ s) {b : ℝ → ℝ}
    (c : ContDiff ℝ ∞ b) (k : HasCompactSupport b) :
    ∃ C > (0:ℝ), ∀ x, Bound s (series s b x) (C * ‖x‖^2) := by
  let M := ∫ ξ, cost s 1 (fun t => (b t : ℂ)) ξ
  have pm : 0 ≤ M := integral_nonneg (fun _ => by unfold cost; positivity)
  have p (j : FaceMode) : 0 < R j 0 := zero_lt_one.trans_le (one_le _ _)
  refine ⟨M+1,by positivity,?_⟩
  intro x
  constructor
  · intro j
    have kb := (k.comp_left (g := Complex.ofReal) Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.mulLeft₀ (R j 0) (p j).ne')
    apply finite _ _ (kb.mul_right (f' := fun _ => realCoeff (amplitude s x) j))
    change ContDiff ℝ ∞ (fun t : ℝ => (b (R j 0 * t) : ℂ) * realCoeff (amplitude s x) j)
    exact (Complex.ofRealCLM.contDiff.comp (c.comp (contDiff_const.mul contDiff_id))).mul contDiff_const
  let f := fun j => (R j 0 ^ s * ‖loadCoeff (synthesis s x) j‖)^2
  have eq (j) : (∫ ξ, cost s (R j 0) (series s b x j) ξ) = f j * M := by
    unfold f M series
    rw [loadCoeff_synthesis hs,cost_scale _ (p j)]
  simp only [eq]
  have sm : Summable f := loadCoeff_synthesis_summable hs x
  refine ⟨sm.mul_right _,?_⟩
  have h : (∑' j, f j) ≤ ‖x‖^2 := by
    apply sm.tsum_le_of_sum_le
    intro S
    simpa only [f,loadMass,Frequency.weight,Nat.add_sub_cancel,mul_pow] using loadMass_synthesis hs S x
  rw [tsum_mul_right,mul_comm]
  exact mul_le_mul (by linarith) h (tsum_nonneg (fun _ => sq_nonneg _)) (by positivity)

end LiftAudit.Collar

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
