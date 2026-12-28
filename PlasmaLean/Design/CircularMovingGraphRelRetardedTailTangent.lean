/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailRay
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarScan

/-! # A split bound for the angular integral on a sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tail


variable {A L C B R : ℝ} {g : Total} {K : Space → ℝ} {a : Space}
    {m : Fin 6 → ℝ} {b : Symbol}

theorem on_sphere (ck : Continuous K) (hk : HasCompactSupport K) (A : ℝ) (g : Total) (r : ℝ) :
    Integrable (fun w : Ray => probe A g K (r • (w:Space))) sphereLaw := by
  have d : Continuous (fun w : Ray => probe A g K (r • (w:Space))) :=
    (probe_move ck hk A g).comp (show Continuous (fun w : Ray => r • (w:Space)) by fun_prop)
  simpa only [IntegrableOn,Measure.restrict_univ] using
    d.continuousOn.integrableOn_compact (μ:=sphereLaw) isCompact_univ

theorem tangent_uniform (pm : ∀ i, 0 < m i) (e : Smooth b) (C A : ℝ) :
    ∃ M ≥ 0, ∀ L, ∃ N ≥ 0,
      ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K → (∫ x, |K x|) ≤ 1 →
      ∀ {g : Total}, Box C g →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall (0:Space) L → g z = 0) → ∀ r : ℝ,
      |∫ w : Ray, ∫ z : Phase, g z * (r *
        fderiv ℝ K (z.1-r • (w:Space)) (tangent m b z.2.1 z.2.2 w)) ∂ν ∂sphereLaw| ≤
          M + N * ∫ w : Ray, probe A g K (r • (w:Space)) ∂sphereLaw := by
  obtain ⟨B,p,u⟩ := tangent_bounds pm e A
  let X := Species.μ.real (allSlots A) * (|C| * B)
  refine ⟨sphereLaw.real univ * X,by unfold X; positivity,?_⟩
  intro L
  obtain ⟨R,r,d⟩ := tangent_bounds pm e L
  refine ⟨R,r,?_⟩
  intro K ck hk nk g box off v
  rw [tangent_phase_parts pm e ck hk off v,abs_neg,← Real.norm_eq_abs]
  have j := (on_sphere ck.continuous hk A g v).const_mul R
  have l : Integrable (fun _ => X) sphereLaw := integrable_const _
  refine (norm_integral_le_of_norm_le (l.add j) ?_).trans ?_
  · filter_upwards with w
    refine (norm_integral_le_integral_norm _).trans ?_
    refine split_cost ck.continuous hk nk p r (box_abs box) off ?_ ?_
    · intro z h
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (u _ _ (mem_closedBall_zero_iff.mp h) w).2 (abs_nonneg _)
    intro z h
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (d _ _ (mem_closedBall_zero_iff.mp h) w).2 (abs_nonneg _)
  rw [integral_add' l j,integral_const,smul_eq_mul,integral_const_mul]

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
