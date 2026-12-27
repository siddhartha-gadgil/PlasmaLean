/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumExtract

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox complexify)
theorem common_slots {L : ℝ} {K : Set Spacetime}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (h : ∀ i, ∀ z : ℕ → ℕ, StrictMono z → ∃ a : ℕ → ℕ, StrictMono a ∧
      Convergent K L ((F i ∘ z) ∘ a) (g i)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i, Convergent K L (F i ∘ z) (g i) := by
  have e (S : Finset (Fin 6)) : ∃ z : ℕ → ℕ, StrictMono z ∧
      ∀ i ∈ S, Convergent K L (F i ∘ z) (g i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,w⟩ := ih
      obtain ⟨a,ha,v⟩ := h i z hz
      refine ⟨z ∘ a,hz.comp ha,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact v
      exact (w j u).subseq ha
  simpa using e Finset.univ

theorem all_species {q m : Fin 6 → ℝ} {T : ℝ} {ρ M N P R δ : ℕ → ℝ}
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
    {g : Fin 6 → Spacetime → Space → ℝ} (b : ∀ i, BoundedBox χ L C (complexify (g i)))
    (w : ∀ i, Average.WeakMoments (volume.restrict K) L (F i) (g i)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i, Convergent K L (F i ∘ z) (g i) := by
  apply common_slots
  intro i z hz
  exact moment_subseq (a:=fun n => a (z n)) (f:=f ∘ z) (k:=k ∘ z) (D:=D ∘ z)
    (u:=u ∘ z) (δ:=δ ∘ z) (R:=R ∘ z) (x₀:=x₀ ∘ z) (u₀:=u₀ ∘ z) (F:=F i ∘ z)
    (fun n => r (z n)) i (ct i) (pr i) (fun n => pd (z n)) (fun n => cf (z n))
    (fun n => ca (z n)) c kc sub (fun n => bd (z n)) (fun n => mf i (z n))
    (fun n => fi i (z n)) (fun n => ri i (z n)) pl (fun n => cap (z n))
    mk fk one (b i) (fun φ d S ms => (w i φ d S ms).comp hz.tendsto_atTop)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
