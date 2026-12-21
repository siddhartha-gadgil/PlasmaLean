/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonLimit

/-! # Error and correction budgets for shrinking strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure Budget where
  A : ℝ
  B : ℝ
  D : ℝ
  e : ℕ → ℝ
  ha : 0 < A
  hb : 1 ≤ B
  hd : 0 ≤ D
  hn : ∀ n, 0 ≤ e n
  step : ∀ n, e (n+1) ≤ A * B^n * (e n)^2
  small : A*B*e 0 ≤ 1/2
  near : 2*D*e 0 ≤ 1/2

namespace Budget
variable (d : Budget)

def cost (n : ℕ) := d.D * (d.B^n*d.e n)

theorem summable : Summable d.cost :=
  (newton_decay d.ha d.hb d.hn d.step d.small).2.1.mul_left _

theorem total : ∑' n, d.cost n ≤ 1/2 := by
  have h := (newton_decay d.ha d.hb d.hn d.step d.small).2.2
  unfold cost
  rw [tsum_mul_left]
  linarith [d.near,mul_le_mul_of_nonneg_left h d.hd]

theorem vanish : Tendsto d.e atTop (𝓝 0) := by
  have lim := (newton_decay d.ha d.hb d.hn d.step d.small).2.1.tendsto_atTop_zero
  exact squeeze_zero d.hn (fun n => le_mul_of_one_le_left (d.hn n)
    (one_le_pow₀ d.hb)) lim

theorem exact_zero {f : ℕ → ℝ} {y : ℝ} (lim : Tendsto f atTop (𝓝 y))
    (bd : ∀ n, |f n| ≤ d.e n) : y = 0 :=
  tendsto_nhds_unique lim (squeeze_zero_norm (fun n => by simpa using bd n) d.vanish)

structure Corrections (f : ℕ → Label) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (f n)
  point : ∀ z, ∃ C : ℝ, ∀ n, dist (f n z) (f (n+1) z) ≤ C*d.cost n
  step : ∀ n z, dist (fderiv ℝ (f n) z) (fderiv ℝ (f (n+1)) z) ≤ d.cost n

theorem Corrections.limit {d : Budget} {f : ℕ → Label} (h : d.Corrections f) :
    ∃ g, Converges f g ∧ ∀ z, dist (fderiv ℝ (f 0) z) (fderiv ℝ g z) ≤ 1/2 := by
  have point (z) : Summable fun n => dist (f n z) (f (n+1) z) := by
    obtain ⟨C,bd⟩ := h.point z
    exact Summable.of_nonneg_of_le (fun _ => dist_nonneg) bd (d.summable.mul_left C)
  obtain ⟨g,c,b⟩ := label_limit d.summable h.smooth point h.step
  exact ⟨g,c,fun z => (b z).trans d.total⟩

end Budget

end PlasmaLean.Circular.CoilControl.Newton
