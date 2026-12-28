/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWindow

/-! # Strong coefficient convergence with signed and absolute discrepancy pairings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column.Change.WeakSpin

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} {B : ℝ}

/-- An integrable sequence with a specified strong limit. -/
structure Strong (μ : Measure Ω) (f : ℕ → Ω → ℝ) (F : Ω → ℝ) : Prop where
  integrable : ∀ n, Integrable (f n) μ
  target : Integrable F μ
  conv : Tendsto (fun n => ∫ y, ‖f n y - F y‖ ∂μ) atTop (𝓝 0)

namespace Strong

theorem small (h : Strong μ f F) : SmallL1 μ (fun n y => f n y - F y) :=
  ⟨fun n => (h.integrable n).sub h.target,h.conv⟩

theorem add (h : Strong μ f F) (t : Strong μ g G) :
    Strong μ (fun n y => f n y + g n y) (fun y => F y + G y) := by
  refine ⟨fun n => (h.integrable n).add (t.integrable n),h.target.add t.target,?_⟩
  have a := h.small.add t.small
  exact a.limit.congr fun n =>
    integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [add_sub_add_comm,Real.norm_eq_abs])

theorem neg (h : Strong μ f F) :
    Strong μ (fun n y => -f n y) (fun y => -F y) := by
  refine ⟨fun n => (h.integrable n).neg,h.target.neg,?_⟩
  exact h.conv.congr fun n =>
    integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [neg_sub_neg,norm_sub_rev])

theorem sub (h : Strong μ f F) (t : Strong μ g G) :
    Strong μ (fun n y => f n y - g n y) (fun y => F y - G y) := h.add t.neg

theorem norm (h : Strong μ f F) :
    Strong μ (fun n y => ‖f n y‖) (fun y => ‖F y‖) := by
  refine ⟨fun n => (h.integrable n).norm,h.target.norm,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h.conv
  intro n
  apply integral_mono (((h.integrable n).norm.sub h.target.norm).norm)
    (((h.integrable n).sub h.target).norm)
  intro y
  exact abs_norm_sub_norm_le _ _

theorem constant (h : Integrable F μ) : Strong μ (fun _ => F) F :=
  ⟨fun _ => h,h,by simp⟩

theorem multiply (h : Strong μ f F) (m : Measurable G) (b : ∀ᵐ y ∂μ, ‖G y‖ ≤ B) :
    Tendsto (fun n => ∫ y, f n y * G y ∂μ) atTop (𝓝 (∫ y, F y * G y ∂μ)) :=
  Weak.vary (f:=fun _ => G) (fun _ _ => tendsto_const_nhds) (fun _ => m) (fun _ => b)
    h.target h.integrable h.conv

theorem multiply_left (h : Strong μ f F) (m : Measurable G) (b : ∀ᵐ y ∂μ, ‖G y‖ ≤ B) :
    Tendsto (fun n => ∫ y, G y * f n y ∂μ) atTop (𝓝 (∫ y, G y * F y ∂μ)) := by
  simp_rw [mul_comm (G _)]
  exact h.multiply m b

end Strong

/-- Control the finite-jump residual by the physical source mismatch
and the residual evaluated at the comparison source. -/
theorem error_split {φ Q S K : Ω → ℝ}
    (m : Measurable φ) (b : ∀ᵐ y ∂μ, ‖φ y‖ ≤ B) (p : ∀ y, 0 ≤ φ y)
    (a : Integrable Q μ) (c : Integrable S μ) (d : Integrable K μ) :
    Integrable (fun y => φ y * |Q y - K y|) μ ∧
    ((∫ y, φ y * |Q y - K y| ∂μ) ≤
      (∫ y, φ y * |Q y - S y| ∂μ) + ∫ y, φ y * |S y - K y| ∂μ) := by
  have j := (a.sub d).abs.bdd_mul m.aestronglyMeasurable b
  have x := (a.sub c).abs.bdd_mul m.aestronglyMeasurable b
  have y := (c.sub d).abs.bdd_mul m.aestronglyMeasurable b
  refine ⟨j,?_⟩
  erw [← integral_add x y]
  apply integral_mono j (x.add y)
  intro z
  simp only [Pi.add_apply,Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (p _)

/-- The sign of the dual generator is unrestricted. -/
theorem pair_split {V P H X : Ω → ℝ} {C : ℝ}
    (v : Integrable V μ) (p : Measurable P) (h : Measurable H) (x : Measurable X)
    (b : ∀ᵐ y ∂μ, ‖P y - H y‖ ≤ B) (e : ∀ᵐ y ∂μ, ‖X y - H y‖ ≤ C) :
    Integrable (fun y => V y * |P y - X y|) μ ∧
    ((∫ y, V y * |P y - X y| ∂μ) ≤
      (∫ y, V y * |P y - H y| ∂μ) + ∫ y, |V y| * |X y - H y| ∂μ) := by
  have f : ∀ᵐ y ∂μ, ‖P y - X y‖ ≤ B + C := by
    filter_upwards [b,e] with y a d
    exact (norm_sub_le_norm_sub_add_norm_sub (P y) (H y) (X y)).trans
      (add_le_add a ((norm_sub_rev _ _).trans_le d))
  have u := v.mul_bdd (p.sub x).norm.aestronglyMeasurable
    (f.mono fun _ r => (norm_norm _).trans_le r)
  have j := v.mul_bdd (p.sub h).norm.aestronglyMeasurable
    (b.mono fun _ r => (norm_norm _).trans_le r)
  have k := v.abs.mul_bdd (x.sub h).norm.aestronglyMeasurable
    (e.mono fun _ r => (norm_norm _).trans_le r)
  refine ⟨u,?_⟩
  erw [← integral_add j k]
  apply integral_mono u (j.add k)
  intro y
  change V y * |P y - X y| ≤ V y * |P y - H y| + |V y| * |X y - H y|
  rw [← sub_le_iff_le_add',← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have l := abs_norm_sub_norm_le (P y-X y) (P y-H y)
  simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_left,abs_sub_comm (H y)] using l

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
