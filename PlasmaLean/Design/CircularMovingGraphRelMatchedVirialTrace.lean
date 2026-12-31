/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialRows

/-! # Pressure trace and Maxwell energy in kinetic units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- In three dimensions the trace of the magnetic stress is exactly
the field energy density. -/
theorem trace_row (p : ℝ) (B : Space) :
    (∑ i, ⟪row p B (frame i),frame i⟫) = 3*p + ‖B‖^2/2 := by
  have a (i : Fin 3) : ⟪frame i,frame i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,frame.orthonormal.1,one_pow]
  simp only [row,inner_sub_left,real_inner_smul_left,a,mul_one,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have q : (∑ i, ⟪frame i,B⟫ * ⟪B,frame i⟫) = ⟪B,B⟫ := by
    simp_rw [mul_comm (⟪frame _,B⟫)]
    exact frame.sum_inner_mul_inner B B
  rw [q,real_inner_self_eq_norm_sq]
  ring

/-- The actual mean pressure is the trial pressure plus a third of
the trace of the supported symmetric correction. -/
theorem trace_difference (J : Gaps u) (S : Space → Space →ₗ[ℝ] Space) (r : ℝ) (x : Space) :
    (∑ i, ⟪LaunchStress.corrected J r S (frame i) x - reference v x (frame i),frame i⟫) =
      3 * (J.pressure r x + thirdTrace (S x) - v.v.pressure 32 28.8 x) +
        (‖Residual.field v r x‖^2 - ‖v.v.field v.H x‖^2)/2 := by
  simp only [LaunchStress.corrected,stress,reference,inner_sub_left,inner_add_left,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,trace_row,thirdTrace]
  ring

/-- Compact virial identity without an exterior boundary integral.
The two differences are combined before integration. -/
theorem trace_balance (p : 0 < r) (a : Correction J r M S)
    (sub : cthickening r (outsideRegion v) ⊆ v.W)
    (d : ∀ x ∈ v.W, ∀ e, fieldDiv (LaunchStress.corrected J r S e) x = 0) :
    (∫ x, 3 * (J.pressure r x + thirdTrace (S x) - v.v.pressure 32 28.8 x) +
        (‖Residual.field v r x‖^2 - ‖v.v.field v.H x‖^2)/2) = 0 := by
  simp_rw [← trace_difference]
  rw [integral_finsetSum _ (fun i _ => (rows p a sub d (frame i) (frame i)).1)]
  exact Finset.sum_eq_zero fun i _ => (rows p a sub d (frame i) (frame i)).2

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
