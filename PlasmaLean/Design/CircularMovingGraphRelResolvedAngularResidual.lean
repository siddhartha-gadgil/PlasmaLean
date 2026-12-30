/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularEquation

/-! # The generator defect tends strongly to zero uniformly away from launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {ν : Fin 6 → ℝ → ℝ}
  (m : ∀ i, Measurable (ν i)) (n : ∀ i, ∀ r : ℝ, 0 ≤ r → 0 ≤ ν i r)


/-- A single majorant for the errors at all times after ε. -/
def error (x : Zone a c 1) (q : ℝ) (D : Data) (ν : Fin 6 → ℝ → ℝ)
    (γ ε : ℝ) (z : Phase₀) :=
  ∑ k, errorCoeff k (ν z.2.1 ‖z.2.2‖) γ ε * |piece x q D k z.2.1 z.1 z.2.2|

variable {γ ε s : ℝ}

include n

theorem error_bound (x : Zone a c 1) (q : ℝ) (D : Data)
    (p : 0 < γ) (e : 0 < ε) (z : Phase₀) :
    |error x q D ν γ ε z| ≤ ε⁻¹ * envelope x q D z := by
  rw [error,envelope,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_abs]
  exact mul_le_mul_of_nonneg_right ((errorCoeff_decreasing k (n _ _ (norm_nonneg _))
    p le_rfl).trans (errorCoeff_bound k (n _ _ (norm_nonneg _)) p.le e)) (abs_nonneg _)

theorem mismatch_bound (x : Zone a c 1) (q : ℝ) (D : Data)
    (p : 0 < γ) (g : ε ≤ s) (z : Phase₀) :
    |(jump ν γ (angular x q D ν s) - speed x q D ν s) z| ≤ error x q D ν γ ε z := by
  rw [mismatch,weighted,error]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (errorCoeff_decreasing k
    (n _ _ (norm_nonneg _)) p g) (abs_nonneg _)

theorem error_limit (x : Zone a c 1) (q : ℝ) (D : Data) (ε : ℝ) (z : Phase₀) :
    Tendsto (fun γ => error x q D ν γ ε z) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : 𝓝 (0:ℝ) = 𝓝 (∑ _ : Mode, (0:ℝ)) := by simp
  rw [h₀]
  unfold error errorCoeff
  refine tendsto_finsetSum _ fun k _ => ?_
  let a := ν z.2.1 ‖z.2.2‖
  have h := (rate_limit k (n z.2.1 _ (norm_nonneg z.2.2))).const_sub (level k*a)
  simpa only [a,sub_self,mul_zero,zero_mul] using
    (h.const_mul (Real.exp (-(level k*a)*ε))).mul_const |piece x q D k z.2.1 z.1 z.2.2|

include m in
omit n in
theorem errorCoeff_measurable (γ ε : ℝ) (k : Mode) (i : Fin 6) :
    Measurable (fun r => errorCoeff k (ν i r) γ ε) := by
  have a := m i
  have b := rate_measurable k a γ
  unfold errorCoeff
  exact ((measurable_const.mul a).neg.mul measurable_const).exp.mul
    ((measurable_const.mul a).sub b)

include l m

omit n in
theorem mismatch_measurable (γ s : ℝ) :
    Measurable (jump ν γ (angular x q D ν s) - speed x q D ν s) := by
  rw [mismatch]
  exact weighted_measurable l (errorCoeff_measurable m γ s)

omit n in
theorem error_measurable (γ ε : ℝ) : Measurable (error x q D ν γ ε) := by
  apply phase_measurable
  intro i
  apply Finset.measurable_fun_sum
  intro k _
  exact ((errorCoeff_measurable m γ ε k i).comp measurable_snd.norm).mul (piece_smooth l k i).continuous.abs.measurable

theorem error_strong (e : 0 < ε) :
    Tendsto (fun γ => eLpNorm (error x q D ν γ ε) 2 m₀) (𝓝[>] 0) (𝓝 0) := by
  refine strong_zero ((envelope_memLp l 2).const_mul ε⁻¹)
    (Eventually.of_forall fun γ => (error_measurable l m γ ε).aestronglyMeasurable)
    ?_ (Eventually.of_forall (error_limit n x q D ε))
  filter_upwards [self_mem_nhdsWithin] with γ p
  exact Eventually.of_forall (error_bound n x q D p e)

theorem mismatch_strong (e : 0 < ε) {B : ℝ} (b : 0 < B) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ s : ℝ, ε ≤ s →
      eLpNorm (jump ν γ (angular x q D ν s) - speed x q D ν s) 2 m₀ < ENNReal.ofReal B := by
  filter_upwards [self_mem_nhdsWithin,(error_strong l m n e).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr b))] with γ p h s g
  refine lt_of_le_of_lt (eLpNorm_mono (mismatch_measurable l m γ s).aestronglyMeasurable ?_) h
  intro z
  exact (mismatch_bound n x q D p g z).trans (le_abs_self _)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
