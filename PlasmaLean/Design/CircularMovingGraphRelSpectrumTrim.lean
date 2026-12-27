/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumBall
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageMoments

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime)
def trim (L : ℝ) (F : XP → ℝ) : XP → ℝ :=
  (univ ×ˢ closedBall 0 L).indicator F

theorem Represents.trimmed {F : XP → ℝ} {i : Fin 6} {w : ℝ → Total} {T L : ℝ}
    (r : Represents T i w F)
    (bd : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → w t z = 0) :
    Represents T i w (trim L F) := by
  filter_upwards [r,ae_restrict_mem measurableSet_Ioc] with t e ht
  filter_upwards [e,Measure.ae_ae_of_ae_prod (bd t (Ioc_subset_Icc_self ht))] with x l b
  filter_upwards [l,Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod b) i] with v d h
  by_cases j : v ∈ closedBall (0:Space) L
  · simp [trim,j,d]
  simp [trim,j,h j]

theorem trimmed_observe {L : ℝ} (pl : 0 < L) (φ : Space → ℝ) (F : XP → ℝ) (x : Spacetime) :
    let κ : ContDiffBump (0 : Space) := ⟨L,L+1,pl,lt_add_one _⟩
    Average.observe (L+1) (κ * φ) (fun z => trim L F z) x =
    Average.observe L φ (fun z => F z) x := by
  intro κ
  unfold Average.observe Average.mode
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with v
  by_cases e : v ∈ closedBall (0:Space) L
  · have a := κ.one_of_mem_closedBall (x:=v) e
    have u : v ∈ closedBall (0:Space) (L+1) := closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) e
    simp [trim,indicator_of_mem u,a,e]
  simp [trim,e,Set.indicator]

theorem capped_moment {q m : Fin 6 → ℝ} {T : ℝ} {ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell}
    {a : ∀ n, Source q T (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    (r : ∀ n, Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (i : Fin 6) (ct : ContinuousOn (rate i) (Ioi 0)) (pr : ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T*N n)+N n ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    (sub : tsupport χ ⊆ slab T)
    {J : ℝ} (bd : ∀ n, (∫ x in tsupport χ, (intensity (E (k n) p (u n))
      (B (k n) p (D n) (u n)) x)^2) ≤ J)
    {F : ℕ → XP → ℝ} (mf : ∀ n, Measurable (F n)) (fi : ∀ n, Integrable (F n) volume)
    (ri : ∀ n, Represents T i (f n) (F n))
    {L : ℝ} (pl : 0 < L)
    (cap : ∀ n t, t ∈ Icc 0 T → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {φ : Space → ℝ} (d : ContDiff ℝ ∞ φ) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Lp ℂ 2 (volume : Measure Spacetime),
      Tendsto (fun n => ∫ x, ‖χ x * Average.observe L φ (fun w => F (z n) w) x -
        g x‖^2) atTop (𝓝 0) := by

  let κ : ContDiffBump (0 : Space) := ⟨L,L+1,pl,lt_add_one _⟩
  have e : tsupport ((κ : Space → ℝ) * φ) ⊆ closedBall (0:Space) (L+1) := by
    have h : closedBall (0:Space) (L+1) = tsupport (κ : Space → ℝ) := κ.tsupport_eq.symm
    rw [h]
    exact closure_mono fun x a b => a (by simp [show κ x = 0 from b])
  have ms : MeasurableSet ((univ : Set Spacetime) ×ˢ closedBall (0:Space) L) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  have l := compact_moment r i ct pr pd cf ca c kc sub bd (F:=fun n => trim L (F n))
    (fun n => (mf n).indicator ms) (fun n => (fi n).indicator ms)
    (fun n => (ri n).trimmed (cap n)) (κ.contDiff.mul d) e
  have j (n) (x : Spacetime) :
      Average.observe (L+1) (fun v => κ v * φ v) (fun w => trim L (F n) w) x =
      Average.observe L φ (fun w => F n w) x := trimmed_observe pl φ (F n) x
  simpa only [j] using l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
