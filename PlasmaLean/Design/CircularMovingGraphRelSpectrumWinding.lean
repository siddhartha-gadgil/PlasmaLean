/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumThroughout

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

section

variable {q m : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {T ρ M N P δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source q (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {p : ∀ n, 0 ≤ T n} {Q₁ Q₂ : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {f : ℕ → ℝ → Total}

theorem KineticPath.throughout
    (r : ∀ n, KineticPath (a n) h m pm (p n) (Q₁ n) (Q₂ n) (δ n) (x₀ n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T n*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T n*N n)+N n ≤ C)
    {L : ℝ} (pl : 0 < L)
    (off : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {S : ℝ} (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ T n) :
    ∃ F : Fin 6 → ℕ → Spacetime → Space → ℝ,
      (∀ i n, Measurable (Function.uncurry (F i n)) ∧ Integrable (Function.uncurry (F i n)) volume ∧
        Represents (T n) i (f n) (Function.uncurry (F i n)) ∧
        ∀ x v, v ∉ closedBall 0 L → F i n x v = 0) ∧
      ∀ center : ℕ → Space,
      (∀ d : ℝ, 0 ≤ d → ∃ J : ℝ, ∀ n t, t ∈ Icc 0 (T n) →
        (∫ x in ball (center n) d, ‖(Q₁ n).val t x‖^2) +
        (∫ x in ball (center n) d, ‖(Q₂ n).val t x‖^2) ≤ J) →
      ∃ z : ℕ → ℕ, StrictMono z ∧
        ∃ g : Fin 6 → Spacetime → Space → ℝ,
        let W := fun i n x => F i (z n) (move (center (z n)) x)
        (∀ i, LimitBox C (g i)) ∧
        (∀ᵐ x ∂volume.restrict (slab S), TestsAt L W g x) ∧ Throughout S L W g := by
  obtain ⟨F,rep⟩ := KineticPath.run_representatives r off
  refine ⟨F,rep,fun center loc => exhaust (F:=fun i n x => F i n (move (center n) x)) ps ?_⟩
  intro s hs K ck sub z hz
  obtain ⟨y,hy,le⟩ := extraction_of_eventually_atTop (hz.tendsto_atTop.eventually (reach s hs.2))
  let j := z ∘ y
  obtain ⟨w,hw,g,good⟩ := KineticPath.run_extract (T:=T ∘ j) (a:=fun n => a (j n))
    (Q₁:=Q₁ ∘ j) (p:=fun n => p (j n)) (Q₂:=Q₂ ∘ j) (δ:=δ ∘ j)
    (x₀:=x₀ ∘ j) (f:=f ∘ j)
    (F:=fun i => F i ∘ j) (fun n => r (j n)) ct pr (fun n => pd (j n))
    (fun n => cf (j n)) (fun n => ca (j n)) pl hs.1 le (fun i n => rep i (j n))
    (center ∘ j) (fun r' pr' => (loc r' pr').imp fun _ h => fun n => h (j n)) ck sub
  exact ⟨y ∘ w,hy.comp hw,g,good⟩

end

variable {K₀ : Set Space} {l : ℝ} {j : Jet K₀ 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a₀ : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {C₀ : ℝ} {x : Rel.Kernel.Zone a₀ c 1}
    {y : Rel.Kernel.Zone a₀ c 0.9} {e : ℝ}

variable {T ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source (charges e) (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}

/-- Every stopped pulse from this winding has velocity averaging compactness
on translated windows, independent of the smoothing scales and spatial dilations. -/
theorem winding_throughout (b : LaunchCap.Bounds v H C₀)
    {d P₀ R₀ Λ ε : ℕ → ℝ}
    {base : ℕ → Total} (init : ∀ n, Initialized v H x y e (d n) (M n) (P₀ n) (R₀ n) (Λ n) (base n) (u₀ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (bg : ∀ n t z, (D n).val t z =
      ∫ w, (k n).f (z-w) • (H ∘ Dilation.back (Λ n)) w)
    (r : ∀ n, Pulse (a n) h masses masses_pos (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T n*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T n*N n)+N n ≤ C)
    {L : ℝ} (pl : 0 < L)
    (off : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {T₀ : ℝ} (up : ∀ n, T n ≤ T₀) {S : ℝ} (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ T n) :
    ∃ F : Fin 6 → ℕ → Spacetime → Space → ℝ,
      (∀ i n, Measurable (Function.uncurry (F i n)) ∧ Integrable (Function.uncurry (F i n)) volume ∧
        Represents (T n) i (f n) (Function.uncurry (F i n)) ∧
        ∀ x v, v ∉ closedBall 0 L → F i n x v = 0) ∧
      ∀ center : ℕ → Space, ∃ z : ℕ → ℕ, StrictMono z ∧
        ∃ g : Fin 6 → Spacetime → Space → ℝ,
        let W := fun i n x => F i (z n) (move (center (z n)) x)
        (∀ i, LimitBox C (g i)) ∧
        (∀ᵐ x ∂volume.restrict (slab S), TestsAt L W g x) ∧ Throughout S L W g := by
  obtain ⟨F,rep,o⟩ := KineticPath.throughout (fun n => (r n).kineticPath) ct pr pd cf ca pl off ps reach
  refine ⟨F,rep,fun center => o center ?_⟩
  have loc (r' : ℝ) (pr' : 0 ≤ r') :
      ∃ J : ℝ, ∀ n t,
      (∫ x in ball (center n) r', ‖(E (k n) (p n) (u n)).val t x‖^2) +
      (∫ x in ball (center n) r', ‖(B (k n) (p n) (D n) (u n)).val t x‖^2) ≤ J := by
    refine ⟨observedBudget C₀ T₀ C L e r',?_⟩
    intro n t
    have pc := (add_nonneg (a n).safe.start.le (mul_nonneg (p n) (a n).safe.growth)).trans (cf n)
    have cap : ∀ s ∈ Icc 0 (T n), M n+s*N n ≤ C := fun _ hs =>
      (add_le_add_right (mul_le_mul_of_nonneg_right hs.2 (a n).safe.growth) _).trans (cf n)
    exact (b.observed (init n) (unit n) (ph n) (bg n) (r n).evolution pc cap (off n)
      (center n) r' pr' t).trans (observed_mono b.pos (p n) pc (up n))
  exact fun d u => (loc d u).imp fun _ h => fun n t _ => h n t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
