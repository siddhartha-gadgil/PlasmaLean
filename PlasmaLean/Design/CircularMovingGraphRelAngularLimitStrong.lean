/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitMeasure

/-! # Singular angular generator on moving kinetic patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup RelJump
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open scoped NNReal ENNReal ContDiff

variable {L : ℝ} {P : Parameters} {s : Sensors} {v : ℕ → Cell} {u : Cell}

variable {φ : Weight} {r : Fin 6 → ℝ → ℝ} {δ : ℕ → ℝ} {S : ℝ}

theorem jump_bound (a : Test φ) (c : ∀ i, ContDiff ℝ 2 (φ i))
    (h : ∀ i, Measurable (r i)) (b : Singular L r) (S : ℝ) (s : Sensors) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ region S φ, ∀ d > 0, ∀ u : Cell, StoppedCell P s L u →
      ‖cellJump φ r d x u‖ ≤ B := by
  let K := ⋃ i, spacetime '' tsupport (φ i)
  have k : IsCompact K := isCompact_iUnion (fun i => (a.supp i).image spacetime.continuous)
  choose M bm using b
  choose C pc f using fun i => param_op (slice_smooth c i) k (L+1)
  let A := fun i => ∫ v in ball (0:Space) (L+1), (s.v.M*(C i*M i)) / ‖v‖^2
  refine ⟨∑ i, |A i|,by positivity,fun x hx d pd u e => ?_⟩
  rw [jump_split a h]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← slot_ball e i (fun v => rotTest φ r d x (i,v))]
  refine le_trans ?_ (le_abs_self (A i))
  apply norm_integral_le_of_norm_le (AngleTest.majorant (L+1) (s.v.M*(C i*M i)))
  filter_upwards [ae_restrict_of_ae (slot_box e i),AngleTest.off_zero (L+1)] with v hv q
  obtain ⟨p,t⟩ := (bm i).2 v q.1 q.2
  rw [norm_mul,Real.norm_eq_abs (rotTest _ _ _ _ _)]
  refine (mul_le_mul hv (f i x hx.2 v (mem_ball_zero_iff.mp q.1).le _ _ p pd)
    (abs_nonneg _) s.v.mp).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (pc i)) (norm_nonneg _)) s.v.mp).trans_eq ?_
  have := norm_pos_iff.mpr q.2
  field_simp

theorem jump_strong (a : Test φ) (c : ∀ i, ContDiff ℝ 2 (φ i))
    (h : ∀ i, Measurable (r i)) (b : Singular L r) (d : Tendsto δ atTop (𝓝[>] 0))
    (p : ∀ n, 0 < δ n)
    {U : ℕ → Spacetime → Cell} {V : Spacetime → Cell}
    (e : RegionalLimit (volume.restrict (region S φ)) P s L U V) :
    StrongScalar (volume.restrict (region S φ))
      (fun n x => cellJump φ r (δ n) x (U n x)) (fun x => cellLap φ r x (V x)) := by
  obtain ⟨m,k,_⟩ := region_bounds a S
  have : IsFiniteMeasure (volume.restrict (region S φ)) := ⟨by simpa using k⟩
  have j := fun n => jump_meas a h (δ n) (e.seq n)
  have l := e.cells.mono fun x g => jump_converges a c h b d x g
  obtain ⟨B,pb,bnd⟩ := jump_bound (P:=P) a c h b S s
  refine StrongScalar.of_ae j (aestronglyMeasurable_of_tendsto_ae atTop j l) pb ?_ ?_ l
  · intro n
    filter_upwards [ae_restrict_mem m,e.cells] with x hx g
    exact bnd x hx _ (p n) _ (g.seq n)
  filter_upwards [ae_restrict_mem m,e.cells,l] with x hx g t
  exact le_of_tendsto t.norm (Eventually.of_forall fun n => bnd x hx _ (p n) _ (g.seq n))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
