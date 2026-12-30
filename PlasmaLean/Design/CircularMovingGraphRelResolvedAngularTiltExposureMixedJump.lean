/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedSlice

/-! # Convergence of the tritium trial jump on the full phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

theorem scaled_jump (h : Profile X) (T : ℝ)
    (q : Tendsto (fun y => Q y / y) atTop (𝓝 0)) (e : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) T,
        Angular.Bound (y⁻¹ • jump (clock α) δ (X s) - lap (X s)) η := by
  obtain ⟨A,_,r,k,o⟩ := h.support
  let G := (Angular.cylinder A A).indicator (fun _ => (1:ℝ))
  have c := cylinder_compact A A
  have m : MemLp G 2 Species.ν :=
    memLp_indicator_const _ c.measurableSet.nullMeasurableSet _ (Or.inr c.measure_lt_top.ne)
  let b := η / (Angular.size G + 1)
  have b' : 0 < b := div_pos e (add_pos_of_nonneg_of_pos (size_nonneg _) zero_lt_one)
  have j := eventually_all.mpr (fun i => scaled_slice (R:=R) h i k A T q b')
  filter_upwards [j,eventually_gt_atTop 0] with y f p α d
  filter_upwards [eventually_all.mpr (fun i => f i α d)] with δ u s w
  have a := (((jump_meas (cubic_measurable α) δ (h.test s).continuous.measurable).const_smul
    y⁻¹).sub (h.lap_meas s)).aestronglyMeasurable (μ:=Species.ν)
  have v := (self_bound m).smul b
  have z (z : Species.Phase) :
      ‖(y⁻¹ • jump (clock α) δ (X s) - lap (X s)) z‖ ≤ ‖(b • G) z‖ := by
    by_cases n : ‖z.1‖ ≤ A ∧ ‖z.2.2‖ ∈ Icc r A
    · have x := mem_closedBall_zero_iff.mpr n.1
      have q : z ∈ Angular.cylinder A A :=
        ⟨x,trivial,mem_closedBall_zero_iff.mpr n.2.2⟩
      rw [Pi.smul_apply,show G z = 1 from indicator_of_mem q _,smul_eq_mul,mul_one,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos b']
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_le_mul_iff_right₀ p,← abs_of_pos p,← abs_mul,
        abs_of_pos p,mul_sub,mul_inv_cancel_left₀ p.ne']
      exact u z.2.1 s w z.1 x z.2.2 n.2
    have j (p : Space) (l : ‖p‖ = ‖z.2.2‖) : X s (z.1,z.2.1,p) = 0 := by
      by_contra e
      have i := o s (z.1,z.2.1,p) e
      exact n ⟨i.1,l ▸ i.2⟩
    rw [Pi.sub_apply,Pi.smul_apply,jump_zero _ _ j,h.off s j,smul_zero,sub_zero,norm_zero]
    exact norm_nonneg _
  refine ⟨v.mem.mono a (Eventually.of_forall z), (ENNReal.toReal_mono v.mem.eLpNorm_lt_top.ne
    (eLpNorm_mono a z)).trans (v.le.trans ?_)⟩
  rw [abs_of_pos b']
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b'.le).trans_eq
    (div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (size_nonneg _) zero_lt_one).ne')


end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
