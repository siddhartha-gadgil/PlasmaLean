/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateSignal
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionLimit

/-! # Joint scales for the kinetic transport and angular commutators -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

/-- The same rectangles smooth a finite family of equations. The aperture
in the spatial variable decreases relative to the momentum aperture. -/
structure ScalePath where
  a : ℕ → ℝ
  δ : ℕ → ℝ
  window : ∀ n, a n ∈ Ioc 0 1
  positive : ∀ n, 0 < δ n
  narrow : Tendsto a atTop (𝓝 0)
  thin : Tendsto δ atTop (𝓝 0)

namespace ScalePath

def k (b : ScalePath) (n : ℕ) := rectangle (b.a n * b.δ n) (b.δ n)

theorem thin_right (b : ScalePath) : Tendsto b.δ atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨b.thin,Eventually.of_forall b.positive⟩

theorem spatial (b : ScalePath) : Tendsto (fun n => b.a n * b.δ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
    mul_pos (b.window n).1 (b.positive n)⟩
  simpa using b.narrow.mul b.thin

/-- One diagonal choice takes care of finitely many error terms. The
first family allows a loss proportional to the aspect ratio, and the
second has limit zero for each fixed aspect ratio. -/
theorem select {ι κ : Type*} [Finite ι] [Finite κ]
    (F : ι → ℝ → ℝ → ℝ) (G : κ → ℝ → ℝ → ℝ)
    (p : ∀ i a δ, 0 ≤ F i a δ) (q : ∀ j a δ, 0 ≤ G j a δ)
    (h : ∀ i, ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      F i a δ ≤ ε + C*a)
    (l : ∀ j a, a ∈ Ioc (0:ℝ) 1 → Tendsto (G j a) (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (s : 0 < η) :
    ∃ b : ScalePath, (∀ n, b.δ n < η) ∧
      (∀ i, Tendsto (fun n => F i (b.a n) (b.δ n)) atTop (𝓝 0)) ∧
      (∀ j, Tendsto (fun n => G j (b.a n) (b.δ n)) atTop (𝓝 0)) := by
  choose C c using h
  let a := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have t : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have r (n : ℕ) : a n ∈ Ioc (0:ℝ) 1 := by
    unfold a
    exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩
  have w (n : ℕ) : ∃ δ ∈ Ioo 0 (min η (a n)),
      (∀ i, F i (a n) δ ≤ a n + C i*a n) ∧ (∀ j, G j (a n) δ ≤ a n) := by
    have f : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, F i (a n) δ ≤ a n + C i*a n :=
      eventually_all.mpr fun i => c i _ (r n) _ (r n).1
    have g : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j, G j (a n) δ ≤ a n :=
      eventually_all.mpr fun j => ((l j _ (r n)).eventually_lt_const (r n).1).mono
        fun _ b => b.le
    exact (Eventually.and (Ioo_mem_nhdsGT (lt_min s (r n).1)) (f.and g)).exists
  choose δ v m using w
  have d : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun n => (v n).1.le)
      (fun n => (lt_min_iff.mp (v n).2).2.le)
  refine ⟨⟨a,δ,r,fun n => (v n).1,t,d⟩,fun n => (lt_min_iff.mp (v n).2).1,?_,?_⟩
  · intro i
    have y : Tendsto (fun n => a n + C i * a n) atTop (𝓝 0) := by
      simpa using t.add (t.const_mul (C i))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
      (fun n => p i _ _) (fun n => (m n).1 i)
  intro j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => q j _ _) (fun n => (m n).2 j)

end ScalePath

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
