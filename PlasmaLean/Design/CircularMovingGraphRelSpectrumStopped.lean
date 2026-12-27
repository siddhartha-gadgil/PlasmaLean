/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumLimit

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff
open Average (Spacetime BoundedBox complexify)
theorem stopped_moments {q m : Fin 6 → ℝ} {T : ℝ} {ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell}
    {a : ∀ n, Source q T (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    (r : ∀ n, Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T*N n)+N n ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    (sub : tsupport χ ⊆ slab T)
    {J : ℝ} (bd : ∀ n, (∫ x in tsupport χ, (intensity (E (k n) p (u n))
      (B (k n) p (D n) (u n)) x)^2) ≤ J)

    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (fi : ∀ i n, Integrable (Function.uncurry (F i n)) volume)
    (ri : ∀ i n, Represents T i (f n) (Function.uncurry (F i n)))
    {L : ℝ} (pl : 0 < L)
    (cap : ∀ n t, t ∈ Icc 0 T → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {K : Set Spacetime} (mk : MeasurableSet K) (fk : volume K < ⊤) (one : ∀ x ∈ K, χ x = 1)

    : ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i,
      LimitBox C (g i) ∧ Convergent K L (F i ∘ z) (g i) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  have pc := (add_nonneg (a 0).safe.start.le (mul_nonneg p (a 0).safe.growth)).trans (cf 0)
  have ksub : K ⊆ slab T := fun x hx => sub (subset_tsupport χ (by simp [one x hx]))
  have bf (i n) : ∀ᵐ z ∂(volume.restrict K).prod (Average.ν L), F i n z.1 z.2 ∈ Icc 0 C := by
    apply (ri i n).positive (mf i n) _ mk ksub
    intro t ht
    exact ((r n).evolution.box t ht).mono ((add_le_add_right
      (mul_le_mul_of_nonneg_right ht.2 (a n).safe.growth) _).trans (cf n))
  obtain ⟨z,hz,g,b⟩ := weak_six mf pc bf
  have bg (i) : BoundedBox χ L C (complexify (g i)) := by
    refine ⟨Complex.measurable_ofReal.comp (b i).1.1,Eventually.of_forall fun x _ => ?_⟩
    have l := (b i).1.2 x.1 x.2
    simp only [complexify,Complex.norm_real,Real.norm_of_nonneg l.1]
    exact l.2
  obtain ⟨y,hy,t⟩ := all_species (a:=fun n => a (z n)) (f:=f ∘ z) (k:=k ∘ z) (D:=D ∘ z)
    (u:=u ∘ z) (δ:=δ ∘ z) (R:=R ∘ z) (x₀:=x₀ ∘ z) (u₀:=u₀ ∘ z) (F:=fun i => F i ∘ z)
    (fun n => r (z n)) ct pr (fun n => pd (z n)) (fun n => cf (z n))
    (fun n => ca (z n)) c kc sub (fun n => bd (z n)) (fun i n => mf i (z n))
    (fun i n => fi i (z n)) (fun i n => ri i (z n)) pl (fun n => cap (z n))
    mk fk one bg (fun i => (b i).2)
  exact ⟨z ∘ y,hz.comp hy,g,fun i => ⟨(b i).1,t i⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
