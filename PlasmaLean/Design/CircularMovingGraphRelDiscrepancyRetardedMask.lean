/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedFinite

/-! # Lifting the masked discrepancy to the larger source window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {t S T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {g G : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
open Wedge
variable {χ : Space → ℝ} {m : Fin 6 → Remove.Domain → ℝ}

theorem enlarge {C₀ : ℝ} (w : Packet.Discrepancy S L C₀ m) (lr : L ≤ R) :
    Packet.Discrepancy S R C₀ m :=
  ⟨w.size,w.meas,w.bound,fun i x t e =>
    ⟨(w.support i x t e).1,(w.support i x t e).2.trans lr⟩⟩

theorem diff_mask {C₀ : ℝ} (w : Packet.Discrepancy S L C₀ m) (lr : L ≤ R)
    (lt : t ≤ S) (h : IsCompact A) (b : ∀ x, |χ x| ≤ 1) (i : Fin 6)
    (u : ∀ᵐ y ∂phaseMeasure t L A, χ y.1.snd ≠ 0 →
      |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ pulled c m i y) :
    ∀ᵐ y ∂phaseMeasure t R A,
      |restrictSlots χ (slots (cropped L g) - slots (c.phase r)) i y| ≤ pulled c m i y := by
  rw [phaseMeasure,← section_restrict (A:=t) (D:=A) measurableSet_closedBall
      (closedBall_subset_closedBall lr)] at u
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas t h.measurableSet)),
      (ae_restrict_iff' (measurableSet_closedBall.preimage measurable_snd)).mp u] with y hy d
  have p : 0 ≤ pulled c m i y := (w.bound i (Rotate.change c y)
    ⟨hy.1.1,hy.1.2.le.trans lt⟩).1
  simp only [restrictSlots,smul_eq_mul,Pi.sub_apply,slots,Function.uncurry]
  by_cases n : χ y.1.snd = 0
  · simpa [n] using p
  by_cases k : y.2 ∈ closedBall (0:Space) L
  · rw [cropped,indicator_of_mem k,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b _)).trans (d k n)
  simpa [cropped,indicator_of_notMem k,c.phase_off r i _ _ k] using p

theorem mask_reaction {K B : ℝ} {V W : Slots ℝ}
    (h : ∀ᵐ x ∂region t A, plain W R x ≤ K * plain V R x) (le : K ≤ B) :
    ∀ᵐ x ∂region t A, plain (restrictSlots χ W) R x ≤ B * plain (restrictSlots χ V) R x := by
  filter_upwards [h] with x hx
  rw [plain_restrict,plain_restrict,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right le
    (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _))) (abs_nonneg _)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
