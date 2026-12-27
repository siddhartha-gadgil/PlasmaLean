/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumFamily

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox complexify)
open Kernel.Local (StrongMoments average)
def Convergent (K : Set Spacetime) (L : ℝ) (F : ℕ → Spacetime → Space → ℝ)
    (g : Spacetime → Space → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict K, ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => Kernel.Local.average (Average.ν L) φ (F n) x) atTop
      (𝓝 (Kernel.Local.average (Average.ν L) φ g x))) ∧
  StrongMoments (volume.restrict K) (Average.ν L) F g ∧
  ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => ∫ x in K, ‖Kernel.Local.average (Average.ν L) φ (F n) x -
      Kernel.Local.average (Average.ν L) φ g x‖^2) atTop (𝓝 0)

theorem Convergent.subseq {K : Set Spacetime} {L : ℝ} {F : ℕ → Spacetime → Space → ℝ}
    {g : Spacetime → Space → ℝ} (h : Convergent K L F g) {z : ℕ → ℕ} (hz : StrictMono z) :
    Convergent K L (F ∘ z) g :=
  ⟨h.1.mono (fun _ hx φ c => (hx φ c).comp hz.tendsto_atTop),
    fun φ c p => (h.2.1 φ c p).comp hz.tendsto_atTop,
    fun φ c => (h.2.2 φ c).comp hz.tendsto_atTop⟩

theorem moment_subseq {q m : Fin 6 → ℝ} {T : ℝ} {ρ M N P R δ : ℕ → ℝ}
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

    {F : ℕ → Spacetime → Space → ℝ} (mf : ∀ n, Measurable (Function.uncurry (F n)))
    (fi : ∀ n, Integrable (Function.uncurry (F n)) volume)
    (ri : ∀ n, Represents T i (f n) (Function.uncurry (F n)))
    {L : ℝ} (pl : 0 < L)
    (cap : ∀ n t, t ∈ Icc 0 T → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {K : Set Spacetime} (mk : MeasurableSet K) (fk : volume K < ⊤) (one : ∀ x ∈ K, χ x = 1)
    {g : Spacetime → Space → ℝ} (b : BoundedBox χ L C (complexify g))
    (w : Average.WeakMoments (volume.restrict K) L F g) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ Convergent K L (F ∘ z) g := by
  have bF (n) : BoundedBox χ L C (complexify (F n)) := by
    apply (ri n).box (mf n) _ sub
    intro t ht
    filter_upwards [(r n).evolution.box t ht] with y hy
    rw [Real.norm_of_nonneg hy.1]
    exact hy.2.trans ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2
      (a n).safe.growth) _).trans (cf n))
  refine Average.all_moments mk fk one (fun n => Average.phase_box mk one (bF n))
    (Average.phase_box mk one b) w ?_
  intro ψ d
  apply common_ae (f:=fun n j x => χ x * Average.observe L (ψ j) (complexify (F n)) x)
  · exact fun n j => observable_two (F:=Function.uncurry (F n)) kc c.continuous (bF n)
      (d j).continuous
  intro j z
  exact capped_moment (a:=fun n => a (z n)) (f:=f ∘ z) (k:=k ∘ z) (D:=D ∘ z)
    (u:=u ∘ z) (δ:=δ ∘ z) (R:=R ∘ z) (x₀:=x₀ ∘ z) (u₀:=u₀ ∘ z)
    (F:=fun n => Function.uncurry (F (z n)))
    (fun n => r (z n)) i ct pr (fun n => pd (z n)) (fun n => cf (z n))
    (fun n => ca (z n)) c kc sub (fun n => bd (z n)) (fun n => mf (z n))
    (fun n => fi (z n)) (fun n => ri (z n)) pl (fun n => cap (z n)) (d j)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
