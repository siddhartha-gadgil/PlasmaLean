/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalApproximation

/-! # Simultaneous recovery of the momentum gradient and launch trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff
open WeakSpin

private def unitP (j : Fin 3) : Space := EuclideanSpace.single j 1

private theorem reconstruct (A : Space →L[ℝ] ℝ) :
    A = ∑ j, A (unitP j) • (EuclideanSpace.proj j : Space →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : x = ∑ j, x j • unitP j := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three,unitP]
  calc
    A x = A (∑ j, x j • unitP j) := congrArg A h
    _ = _ := by
      rw [map_sum,sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact mul_comm _ _

private theorem gradient_small {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → Space →L[ℝ] ℝ}
    (a : ∀ j, SmallL1 μ (fun n x => F n x (unitP j))) :
    SmallL1 μ (fun n x => ‖F n x‖) := by
  let g := fun j => (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
  have val (n) (x) : F n x = ∑ j, F n x (unitP j) • g j := reconstruct _
  have l (n) : Integrable (F n) μ := by
    rw [funext (val n)]
    exact integrable_finsetSum (f:=fun j x => F n x (unitP j) • g j) Finset.univ (fun j _ => ((a j).finite n).smul_const (g j))
  have t (j : Fin 3) : SmallL1 μ (fun n x => |F n x (unitP j)| * ‖g j‖) := by
    refine ⟨fun n => ((a j).finite n).abs.mul_const _,?_⟩
    simpa only [abs_mul,abs_abs,abs_norm,integral_mul_const,zero_mul] using
      ((a j).limit.mul_const ‖g j‖)
  have b := SmallL1.sum Finset.univ t
  refine ⟨fun n => (l n).norm,?_⟩
  apply squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) _ b.limit
  intro n
  apply integral_mono (l n).norm.abs (b.finite n).abs
  intro x
  dsimp only
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  conv_lhs => rw [val n x]
  simpa only [norm_smul,Real.norm_eq_abs] using
    norm_sum_le Finset.univ (fun j => F n x (unitP j) • g j)
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

private theorem grad_apply {f : Y → ℝ} (c : ContDiff ℝ ∞ f) (x : Y) (u : Space) :
    fderiv ℝ (fun p => f (x.1,p)) x.2 u = fderiv ℝ f x (0,u) := by
  erw [((c.differentiable (by simp) _).hasFDerivAt.comp x.2
    ((hasFDerivAt_const (𝕜:=ℝ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) x.2))).fderiv]
  rfl

theorem gradient_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) :
    SmallL1 (zone T S) (fun n z =>
      ‖fderiv ℝ (fun p => profile r i a b (ks n) z.1 (z.2.1,p)) z.2.2 -
        fderiv ℝ (fun p => averaged r i a b z.1 (z.2.1,p)) z.2.2‖) := by
  apply gradient_small
  intro j
  apply (first_recovery r i pa pb p lim k
    (continuous_const (y:=((0,unitP j) : Y)))).small.congr
  intro n
  filter_upwards with z
  rw [← grad_apply (smooth_slice r i pa pb (p n) _) z.2,
    ← grad_apply (averaged_smooth r i pa pb _) z.2]
  rfl

theorem initial_recovery (i : Fin 6) (b : ScalePath) (k : IsCompact S)
    (p : ∀ n, 0 < ks n) :
    SmallL1 (volume.restrict S) (fun n y =>
      profile r i (b.a n*b.δ n) (b.δ n) (ks n) 0 y - seedProfile l r₀ Z i y) := by
  refine ⟨fun n => ?_,?_⟩
  · exact ((smooth_slice r i (mul_pos (b.window n).1 (b.positive n)) (b.positive n)
      (p n) 0).continuous.continuousOn.integrableOn_compact k).sub
      ((seedProfile_local l r₀ Z i).integrableOn_isCompact k)
  simpa only [profile_initial r i _ _ (p _),pow_one] using b.initial l r₀ Z i k (n:=1) (Or.inl rfl)

private theorem diagonal_three {Ω ι : Type} [MeasurableSpace Ω] [Finite ι] {μ : Measure Ω}
    {A B C : ι → ℕ → ℕ → Ω → ℝ} {ks : ℕ → ℝ} (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (a : ∀ i n, SmallL1 μ (A i n))
    (b : ∀ i n, SmallL1 μ (B i n)) (c : ∀ i n, SmallL1 μ (C i n)) :
    ∃ m : ℕ → ℕ, (∀ n, ks (m n) ≤ ks n ^ 2) ∧
      (∀ i, SmallL1 μ (fun n => A i n (m n))) ∧ (∀ i, SmallL1 μ (fun n => B i n (m n))) ∧
      (∀ i, SmallL1 μ (fun n => C i n (m n))) := by
  let U := fun i : Bool × ι => if i.1 then A i.2 else C i.2
  have d (i) (n) : SmallL1 μ (U i n) := by
    rcases i with ⟨_|_,i⟩
    · exact c _ _
    · exact a _ _
  obtain ⟨m,e,f,g⟩ := diagonal p lim d (fun i n => b i.2 n)
  exact ⟨m,e,fun i => f (true,i),fun i => g (true,i),fun i => f (false,i)⟩

theorem gradient_approximation (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact S) {η R : ℝ} (pe : 0 < η) (s : ∀ x ∈ S, ‖x.2‖ ∈ Icc (2*η) R) :
    ∃ (b : ScalePath) (ks : ℕ → ℝ), (∀ n, b.δ n < η) ∧ (∀ n, 0 < ks n) ∧
      (∀ n, ks n ≤ b.δ n ^ 2) ∧ Tendsto ks atTop (𝓝 0) ∧
      ∀ i, ∀ A ≤ T,
        SmallL1 (zone A S) (fun n z =>
          profile r i (b.a n*b.δ n) (b.δ n) (ks n) z.1 z.2 - speciesPhase r i z.1 z.2) ∧
        SmallL1 (zone A S) (fun n => residual r Q i (rate i) (b.a n*b.δ n) (b.δ n) (ks n)) ∧
        SmallL1 (zone A S) (fun n z =>
          ‖fderiv ℝ (fun p => profile r i (b.a n*b.δ n) (b.δ n) (ks n) z.1 (z.2.1,p)) z.2.2 -
            fderiv ℝ (fun p => averaged r i (b.a n*b.δ n) (b.δ n) z.1 (z.2.1,p)) z.2.2‖) ∧
        SmallL1 (volume.restrict S) (fun n y =>
          profile r i (b.a n*b.δ n) (b.δ n) (ks n) 0 y - seedProfile l r₀ Z i y) := by
  obtain ⟨b,dlt,h⟩ := WeakSpin.approximation r src rate p law k pe s
  have pa n := mul_pos (b.window n).1 (b.positive n)
  have u (i : Fin 6) n := (density_recovery r i (pa n) (b.positive n) b.positive b.thin k).small
  have v (i : Fin 6) n := residual_recovery r src i (law i) (pa n) (b.positive n)
    b.positive b.thin k (fun x hx => (mul_le_mul_of_nonneg_left (dlt n).le
      (show (0:ℝ) ≤ 2 by norm_num)).trans (s _ hx).1)
  obtain ⟨m,c,d₁,d₂,d₃⟩ := diagonal_three b.positive b.thin u v (fun i n =>
    gradient_recovery r i (pa n) (b.positive n) b.positive b.thin k)
  have lim : Tendsto (fun n => b.δ n ^ 2) atTop (𝓝 0) := by simpa using b.thin.pow 2
  refine ⟨b,fun n => b.δ (m n),dlt,fun n => b.positive _,c,
    squeeze_zero (fun _ => (b.positive _).le) c lim,fun i A ha => ?_⟩
  exact ⟨restrict (diagonal_add (d₁ i) (phase_recovery r i k b)) ha,
    restrict (diagonal_zero (d₂ i) (h i)) ha,restrict (d₃ i) ha,initial_recovery r i b k (fun n => b.positive (m n))⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
