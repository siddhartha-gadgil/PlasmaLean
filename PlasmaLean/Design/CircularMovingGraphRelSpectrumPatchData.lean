/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumTranslate

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

open Average (complexify)

/-- Localized streaming data in re-centered coordinates. -/
structure PatchData (K : Set Spacetime) (χ : Spacetime → ℂ) (T L C J m : ℝ)
    (rate : ℝ → ℝ) (δ : ℝ) (U : Spacetime → Space → ℝ) : Prop where
  meas : Measurable (Function.uncurry U)
  pos : ∀ᵐ z ∂(volume.restrict K).prod (Average.ν L), U z.1 z.2 ∈ Icc 0 C
  box : BoundedBox χ L C (complexify U)
  big : BoundedBox χ (L+1) C (complexify U)
  cap : ∀ x ∈ tsupport χ, ∀ v ∉ closedBall 0 L, U x v = 0
  data : ∃ a : Channel → XP → ℂ, (∀ j, BoundedBox χ (L+1) C (clippedChannels a j)) ∧
    (∀ l, SquareBound (L+1) J (Average.localize χ (a (some (some l))))) ∧
    ∀ φ : Space → ℝ, tsupport φ ⊆ closedBall 0 (L+1) →
      Average.InteriorLaw (slab T) (L+1) φ (Average.drift m) (complexify U) a rate δ

theorem PatchData.extract {K : Set Spacetime} {χ : Spacetime → ℂ} {T L C J m : ℝ}
    {rate : ℝ → ℝ} {δ : ℕ → ℝ} {F : ℕ → Spacetime → Space → ℝ}
    (pd : ∀ n, PatchData K χ T L C J m rate (δ n) (F n))
    (hm : 0 < m) (ct : ContinuousOn rate (Ioi 0)) (pr : ∀ r > 0, 0 ≤ rate r)
    (ph : ∀ n, 0 < δ n) (pc : 0 ≤ C) (pl : 0 < L)
    (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ) (sub : tsupport χ ⊆ slab T)
    (ck : IsCompact K) (one : ∀ x ∈ K, χ x = 1)
    {g : Spacetime → Space → ℝ} (b : LimitBox C g)
    (w : Average.WeakMoments (volume.restrict K) L F g) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ Convergent K L (F ∘ z) g := by
  have bg : BoundedBox χ L C (complexify g) := by
    refine ⟨Complex.measurable_ofReal.comp b.1,Eventually.of_forall fun x _ => ?_⟩
    have l := b.2 x.1 x.2
    simp only [complexify,Complex.norm_real,Real.norm_of_nonneg l.1]
    exact l.2
  refine Average.all_moments ck.measurableSet ck.measure_lt_top one
    (fun n => Average.phase_box ck.measurableSet one (pd n).box)
    (Average.phase_box ck.measurableSet one bg) w ?_
  intro ψ d
  apply common_ae (f:=fun n j x => χ x * Average.observe L (ψ j) (complexify (F n)) x)
  · exact fun n j => observable_two (F:=Function.uncurry (F n)) kc c.continuous (pd n).box
      (d j).continuous
  intro j z
  let κ : ContDiffBump (0 : Space) := ⟨L,L+1,pl,lt_add_one _⟩
  have e : tsupport ((κ : Space → ℝ) * ψ j) ⊆ closedBall (0:Space) (L+1) := by
    have h : closedBall (0:Space) (L+1) = tsupport (κ : Space → ℝ) := κ.tsupport_eq.symm
    rw [h]
    exact closure_mono fun x a b => a (by simp [show κ x = 0 from b])
  choose a ba force law using fun n => (pd (z n)).data
  have l := compact_square (u:=fun n => complexify (F (z n))) (a:=a)
    hm ct pr (κ.contDiff.mul (d j)) c kc sub (fun n => ph (z n)) pc
    (fun n => (pd (z n)).big) ba force (fun n => law n _ e)
  have eq (n) (x : Spacetime) :
      χ x * Average.observe (L+1) (fun v => κ v * ψ j v) (complexify (F n)) x =
      χ x * Average.observe L (ψ j) (complexify (F n)) x := by
    by_cases u : x ∈ tsupport χ
    · have a := trimmed_observe pl (ψ j) (Function.uncurry (F n)) x
      refine congrArg (χ x * ·) (Eq.trans ?_ a)
      unfold Average.observe Average.mode
      apply integral_congr_ae
      filter_upwards with v
      by_cases h : v ∈ closedBall (0:Space) L
      · simp [trim,h,complexify,κ]
      simp [trim,h,complexify,(pd n).cap x u v h]
    simp [image_eq_zero_of_notMem_tsupport u]
  simpa only [eq] using l

theorem PatchData.six {K : Set Spacetime} {χ : Spacetime → ℂ} {T L C : ℝ} {J m : Fin 6 → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {δ : ℕ → ℝ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (pd : ∀ i n, PatchData K χ T L C (J i) (m i) (rate i) (δ n) (F i n))
    (hm : ∀ i, 0 < m i) (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i r, 0 < r → 0 ≤ rate i r)
    (ph : ∀ n, 0 < δ n) (pc : 0 ≤ C) (pl : 0 < L)
    (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ) (sub : tsupport χ ⊆ slab T)
    (ck : IsCompact K) (one : ∀ x ∈ K, χ x = 1) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i,
      LimitBox C (g i) ∧ Convergent K L (F i ∘ z) (g i) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using ck.measure_lt_top (μ:=volume)⟩
  obtain ⟨z,hz,g,b⟩ := weak_six (F:=F) (fun i n => (pd i n).meas) pc (fun i n => (pd i n).pos)
  have a : ∃ y : ℕ → ℕ, StrictMono y ∧ ∀ i, Convergent K L ((F i ∘ z) ∘ y) (g i) := by
    apply common_slots
    intro i y hy
    exact PatchData.extract (F:=F i ∘ z ∘ y) (δ:=δ ∘ z ∘ y)
      (fun n => pd i (z (y n))) (hm i) (ct i) (pr i) (fun n => ph _) pc pl c kc sub ck one
      (b i).1 (fun φ d S ms => ((b i).2 φ d S ms).comp hy.tendsto_atTop)
  obtain ⟨y,hy,t⟩ := a
  exact ⟨z ∘ y,hz.comp hy,g,fun i => ⟨(b i).1,t i⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
