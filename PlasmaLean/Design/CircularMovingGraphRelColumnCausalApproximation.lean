/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalDefect

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff
open WeakSpin

theorem diagonal {Ω ι : Type} [MeasurableSpace Ω] [Finite ι] {μ : Measure Ω}
    {A B : ι → ℕ → ℕ → Ω → ℝ} {ks : ℕ → ℝ} (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (a : ∀ i n, SmallL1 μ (A i n))
    (b : ∀ i n, SmallL1 μ (B i n)) :
    ∃ m : ℕ → ℕ, (∀ n, ks (m n) ≤ ks n ^ 2) ∧
      (∀ i, SmallL1 μ (fun n => A i n (m n))) ∧ (∀ i, SmallL1 μ (fun n => B i n (m n))) := by
  have select (n : ℕ) : ∃ j : ℕ, ks j ≤ ks n ^ 2 ∧
      (∀ i, (∫ z, |A i n j z| ∂μ) ≤ ks n) ∧
      (∀ i, (∫ z, |B i n j z| ∂μ) ≤ ks n) := by
    have g : ∀ᶠ j in atTop, ∀ i, (∫ z, |A i n j z| ∂μ) ≤ ks n :=
      eventually_all.mpr fun i => ((a i n).limit.eventually_lt_const (p n)).mono fun _ q => q.le
    have h : ∀ᶠ j in atTop, ∀ i, (∫ z, |B i n j z| ∂μ) ≤ ks n :=
      eventually_all.mpr fun i => ((b i n).limit.eventually_lt_const (p n)).mono fun _ q => q.le
    have j := (lim.eventually_lt_const (pow_pos (p n) 2)).mono fun _ q => q.le
    exact (j.and (g.and h)).exists
  choose m q g h using select
  exact ⟨m,q,fun i => ⟨fun n => (a i n).finite (m n),
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => g n i) lim⟩,
    fun i => ⟨fun n => (b i n).finite (m n),
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => h n i) lim⟩⟩

theorem diagonal_add {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : ℕ → Ω → ℝ} (a : SmallL1 μ (fun n z => A n z - B n z))
    (b : SmallL1 μ (fun n z => B n z - C n z)) :
    SmallL1 μ (fun n z => A n z - C n z) :=
  (a.add b).congr fun _ => ae_of_all _ fun _ => sub_add_sub_cancel _ _ _

theorem diagonal_zero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℕ → Ω → ℝ} (a : SmallL1 μ (fun n z => A n z - B n z))
    (b : SmallL1 μ B) : SmallL1 μ A :=
  (a.add b).congr fun _ => ae_of_all _ fun _ => sub_add_cancel _ _


open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

/-- One spatial path and a common causal width for all species. The actual
classical residual and the error in the density tend to zero on every
shorter time interval, with no loss at the initial face. -/
theorem approximation (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact S) {η R : ℝ} (pe : 0 < η) (s : ∀ x ∈ S, ‖x.2‖ ∈ Icc (2*η) R) :
    ∃ (b : ScalePath) (ks : ℕ → ℝ), (∀ n, b.δ n < η) ∧ (∀ n, 0 < ks n) ∧
      (∀ n, ks n ≤ b.δ n ^ 2) ∧ Tendsto ks atTop (𝓝 0) ∧
      ∀ i, ∀ A ≤ T,
        SmallL1 (zone A S) (fun n z =>
          profile r i (b.a n*b.δ n) (b.δ n) (ks n) z.1 z.2 - speciesPhase r i z.1 z.2) ∧
        SmallL1 (zone A S) (fun n => residual r Q i (rate i) (b.a n*b.δ n) (b.δ n) (ks n)) := by
  obtain ⟨b,dlt,h⟩ := WeakSpin.approximation r src rate p law k pe s
  have pa n := mul_pos (b.window n).1 (b.positive n)
  have u (i : Fin 6) n := (density_recovery r i (pa n) (b.positive n) b.positive b.thin k).small
  have v (i : Fin 6) n := residual_recovery r src i (law i) (pa n) (b.positive n)
    b.positive b.thin k (fun x hx => (mul_le_mul_of_nonneg_left (dlt n).le
      (show (0:ℝ) ≤ 2 by norm_num)).trans (s _ hx).1)
  obtain ⟨m,c,d₁,d₂⟩ := diagonal b.positive b.thin u v
  have lim : Tendsto (fun n => b.δ n ^ 2) atTop (𝓝 0) := by simpa using b.thin.pow 2
  refine ⟨b,fun n => b.δ (m n),dlt,fun n => b.positive _,c,
    squeeze_zero (fun _ => (b.positive _).le) c lim,fun i A ha => ?_⟩
  exact ⟨restrict (diagonal_add (d₁ i) (phase_recovery r i k b)) ha,
    restrict (diagonal_zero (d₂ i) (h i)) ha⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
