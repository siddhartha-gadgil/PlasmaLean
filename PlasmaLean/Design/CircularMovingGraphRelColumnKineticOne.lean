/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticEstimate

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

/-- A terminal weight isolates the possibly singular force and source terms.
The estimate needs no pointwise field bound. -/
theorem ProductLaw.one (h : ProductLaw 2 b T e L d P ν E B u₀ g)
    (p : 2 < b) (t : 0 ≤ T)
    (st : ∀ᵐ z ∂strip T, StoppedCell P s L (cellsOf L g (WithLp.toLp 2 z))) :
    ProductLaw 1 (b-1/4) T e L d P ν E B u₀ g := by
  intro f j ψ c k endp a
  obtain ⟨ξ,g1,g2,g3,g4,g5⟩ := terminal_gate p t
  have gate := h f j ξ g1 g2 g3 g4
  obtain ⟨C,pc,mov⟩ := moving_bounded j P s L
  obtain ⟨ε,_,pe,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose φ sm cp en support approx using fun n => smooth_terminal c k t endp a (pe n)
  have law n := h f j (φ n) (sm n) (cp n) (en n) fun z ne =>
    (support n z ne).trans (by linarith)
  let Z := (univ : Set ℝ) ×ˢ closedBall (0:Space) (b-1/8)
  have iz : Integrable (Z.indicator fun _ => 3*C) (strip T) := by
    apply (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_closedBall)).mpr
    refine integrableOn_const ?_
    rw [strip,Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_lt_top _ _).ne (isCompact_closedBall _ _).measure_lt_top.ne
  have times : ∀ᵐ z ∂strip T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)
  apply Balance3.closed (iz.add gate.kinetic.norm) gate.initial.norm gate.source.norm lim law
  · intro n
    filter_upwards [times,st] with z ht hz
    by_cases o : ‖z.2‖ ≤ b-1/8
    · obtain ⟨v,r⟩ := g5 z ht o
      have l := approx n z ht
      rw [← v] at l
      simp only [Pi.add_apply,indicator_of_mem
        (show z ∈ Z from ⟨mem_univ _,mem_closedBall_zero_iff.mpr o⟩)]
      exact transport_stable j hz pc (pe n).le (mov _ hz) _ _ r l.1 l.2
    have r := lt_of_not_ge o
    simp only [off_transport (support n) r,off_transport a (show b-1/4 < ‖z.2‖ by linarith),
      neg_zero,sub_zero,norm_zero,Pi.add_apply]
    exact mul_nonneg (pe n).le (add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (norm_nonneg _))
  · intro n
    filter_upwards with x
    have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,t⟩
    by_cases o : ‖x‖ ≤ b-1/8
    · have y := (approx n (0,x) ht).2
      rw [← (g5 (0,x) ht o).1] at y
      rw [← mul_sub,norm_mul,norm_mul,mul_left_comm (ε n)]
      exact mul_le_mul_of_nonneg_left y (norm_nonneg _)
    have r : φ n (0,x) = 0 := not_ne_iff.mp fun ne => o (support n _ ne).le
    have v : ψ (0,x) = 0 := not_ne_iff.mp fun ne =>
      o ((a _ ne).le.trans (by linarith))
    rw [r,v,mul_zero,sub_zero,norm_zero]
    exact mul_nonneg (pe n).le (norm_nonneg _)
  intro n
  filter_upwards [times] with z ht
  by_cases o : ‖z.2‖ ≤ b-1/8
  · have y := (approx n z ht).2
    rw [← (g5 z ht o).1] at y
    rw [← mul_sub,norm_mul,norm_mul,mul_left_comm (ε n)]
    exact mul_le_mul_of_nonneg_left y (norm_nonneg _)
  have r : φ n z = 0 := not_ne_iff.mp fun ne => o (support n _ ne).le
  have v : ψ z = 0 := not_ne_iff.mp fun ne =>
    o ((a _ ne).le.trans (by linarith))
  rw [r,v,mul_zero,sub_zero,norm_zero]
  exact mul_nonneg (pe n).le (norm_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
