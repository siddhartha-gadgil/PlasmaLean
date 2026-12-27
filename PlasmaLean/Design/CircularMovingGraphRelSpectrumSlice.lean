/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumSeparated

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

theorem Test.evaluable {φ : Weight} (a : Test φ) (t : ℝ) (w : Total) :
    Integrable (fun z => w z * eval φ t z) ν := by
  obtain ⟨C,b⟩ := a.bound
  exact against (a.eval_cont t) (C:=C) (fun z => by simpa using b t z) w

theorem Test.rot_int {φ : Weight} (a : Test φ)
    {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)) (δ t : ℝ) (w : Total) :
    Integrable (fun z => w z * eval (rotated rate δ φ) t z) ν := by
  obtain ⟨C,b⟩ := a.bound
  let Y := multi h δ
  let J := fun k z => w z * eval φ t (Y.phase k z)
  have i (k) : Integrable (J k) ν := by
    apply ((L1.integrable_coeFn w).norm.mul_const C).mono'
      ((L1.integrable_coeFn w).aestronglyMeasurable.mul
        ((a.eval_cont t).measurable.comp (Y.mp k).measurable).aestronglyMeasurable)
    filter_upwards with z
    change ‖w z * eval φ t (Y.phase k z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using b t (Y.phase k z)) (norm_nonneg _)
  apply ((((integrable_finsetSum _ (fun k (_ : k ∈ Finset.univ) => i k)).div_const 6).sub
    (a.evaluable t w)).div_const δ).congr
  filter_upwards with z
  change ((∑ k, w z * eval φ t (Y.phase k z))/6-w z*eval φ t z)/δ =
    w z * (((∑ k, eval φ t (Y.phase k z))/6-eval φ t z)/δ)
  rw [← Finset.mul_sum]
  ring

def slice (i : Fin 6) (w : Total) (F : Point → ℝ) :=
  ∫ x : Space, ∫ v : Space, w (x,i,v) * F (x,v)

theorem moment_slice {φ : Weight} {t : ℝ} {w : Total} {F : Point → ℝ}
    (i : Fin 6) (a : Integrable (fun z => w z * eval φ t z) ν)
    (e : ∀ j x v, φ j (t,x,v) = if j = i then F (x,v) else 0) :
    moment φ t w = slice i w F := by
  rw [moment,integral_prod _ a,slice]
  apply integral_congr_ae
  filter_upwards [a.prod_right_ae] with x g
  rw [integral_prod _ g,integral_count,Finset.sum_eq_single i]
  · simp only [eval,e,ite_true]
  · intro j _ h
    simp [eval,e,h]
  simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
