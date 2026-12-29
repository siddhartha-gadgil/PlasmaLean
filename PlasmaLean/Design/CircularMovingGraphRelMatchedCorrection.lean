/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedObservable

/-! # The exact density perturbation at full momentum scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
variable {q l P Rₘ C : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space} {f : Densities}

def correction (S : Space →ₗ[ℝ] Space) (u : Space) :=
  thirdTrace S / 32 + (⟪S u,u⟫ - thirdTrace S * ‖u‖^2) / ((calibrated z).moments 1).Q

theorem corrected (q d : ℝ) (S : Space →ₗ[ℝ] Space) (y : PhasePoint) :
    ((calibrated z).profile q 1 (32*d) 0 S).val y =
      distribution z d y + distribution z 1 y * correction z S y.2 := by
  let a := calibrated z
  have e (u : Space) :
      shape (a.number 1 (32*d) S) 0 ((a.moments 1).adjust weights 1) (axes S) u =
        d + correction z S u := by
    unfold a
    rw [shape,Mixture.number,Moments.count,calibrated_total,inner_zero_left,add_zero,
      Moments.adjusted,deviator,correction,one_pow,one_mul,one_mul]
    ring
  have z₃ := vanishing (packets z 3)
    (show (initialLaw z 3).real univ = 0 from congrFun (initial_counts z) 3)
  have z₄ := vanishing (packets z 4)
    (show (initialLaw z 4).real univ = 0 from congrFun (initial_counts z) 4)
  have z₅ := vanishing (packets z 5)
    (show (initialLaw z 5).real univ = 0 from congrFun (initial_counts z) 5)
  rcases y with ⟨i,u⟩
  unfold a at e
  fin_cases i <;> simp [Mixture.profile,Densities.val,Mixture.modulate,Layer.density,
    Moments.deuteron,Moments.electron,distribution,z₃,z₄,z₅] <;>
    rw [e] <;> simp [calibrated,normalize] <;> ring

theorem correction_bound {η : ℝ} (h : ∀ x : Space, |⟪S x,x⟫| ≤ η * ‖x‖^2)
    (u : Space) :
    |correction z S u| ≤ (1/32 + 2*‖u‖^2 / ((calibrated z).moments 1).Q) * η := by
  have v := trace_bound h
  have p := ((calibrated z).moments 1).quad
  rw [correction]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  have j : |⟪S u,u⟫ - thirdTrace S * ‖u‖^2| ≤ 2*‖u‖^2*η := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
    linarith only [h u,mul_le_mul_of_nonneg_right v (sq_nonneg ‖u‖)]
  exact (add_le_add (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 32))
    (div_le_div_of_nonneg_right j p.le)).trans_eq (by ring)

/-- An absolute stress error gives an absolute sup error throughout the
region with unscaled spectrum and no current. -/
theorem perturbation :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d η : ℝ) (S : Space →ₗ[ℝ] Space),
      (∀ x, |⟪S x,x⟫| ≤ η * ‖x‖^2) → ∀ y,
      |((calibrated z).profile q 1 (32*d) 0 S).val y - distribution z d y| ≤ C * η := by
  let B := fun y : PhasePoint => 1/32 + 2*‖y.2‖^2 / ((calibrated z).moments 1).Q
  have c : Continuous B := by unfold B; fun_prop
  have hbc : HasCompactSupport (fun y => distribution z 1 y * B y) :=
    (dist_compact z 1).mul_right
  obtain ⟨C,b⟩ := hbc.exists_bound_of_continuous
    ((dist_cont z 1).mul c)
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro q d η S h y
  have p := (abs_nonneg _).trans (trace_bound h)
  have r := ((calibrated z).moments 1).quad
  have e : 0 ≤ B y := by unfold B; positivity
  have k : |distribution z 1 y| * B y ≤ C := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg e] using b y
  rw [corrected,add_sub_cancel_left,abs_mul]
  apply (mul_le_mul_of_nonneg_left (correction_bound z h y.2) (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k.trans (le_max_right _ _)) p

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
