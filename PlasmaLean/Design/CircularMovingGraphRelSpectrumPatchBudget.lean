/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchRun

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

open GraphMetric GraphMetric.LaunchCap CoilControl

theorem observed_mono {C T S Z P e r : ℝ} (pc : 0 ≤ C)
    (pt : 0 ≤ T) (pz : 0 ≤ Z) (le : T ≤ S) :
    observedBudget C T Z P e r ≤ observedBudget C S Z P e r := by
  have ps := pt.trans le
  have cv : 0 ≤ CapLocal.ceiling (charges e) Z P := by
    unfold CapLocal.ceiling
    positivity
  have pos : 0 ≤ fieldBudget C T Z P e (r+1) := by
    unfold fieldBudget
    positivity
  have b : fieldBudget C T Z P e (r+1) ≤ fieldBudget C S Z P e (r+1) := by
    have j : volume.real (ball (0 : Space) (r+1+T)) ≤ volume.real (ball (0 : Space) (r+1+S)) :=
      measureReal_mono (ball_subset_ball (by gcongr)) measure_ball_lt_top.ne
    unfold fieldBudget
    gcongr
  unfold observedBudget
  dsimp only
  gcongr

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
theorem winding_moments (b : LaunchCap.Bounds v H C₀)
    {d P₀ R₀ Λ ε : ℕ → ℝ}
    (init : ∀ n, Initialized v H x y e (d n) (M n) (P₀ n) (R₀ n) (Λ n) (x₀ n) (u₀ n))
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
    {T₀ : ℝ} (up : ∀ n, T n ≤ T₀) :
    ∃ F : Fin 6 → ℕ → Spacetime → Space → ℝ,
      (∀ i n, Measurable (Function.uncurry (F i n)) ∧ Integrable (Function.uncurry (F i n)) volume ∧
        Represents (T n) i (f n) (Function.uncurry (F i n)) ∧
        ∀ x v, v ∉ closedBall 0 L → F i n x v = 0) ∧
      ∀ (center : ℕ → Space) (S : ℝ), 0 ≤ S → (∀ n, S ≤ T n) →
        ∀ K : Set Spacetime, IsCompact K → K ⊆ slab S →
        ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i,
          LimitBox C (g i) ∧
          Convergent K L (fun n x => F i (z n) (move (center (z n)) x)) (g i) := by
  obtain ⟨F,rep⟩ := run_representatives r off
  refine ⟨F,rep,?_⟩
  intro center S ps le K ck sub
  refine run_extract r ct pr pd cf ca pl ps le rep center ?_ ck sub
  intro r' pr'
  refine ⟨observedBudget C₀ T₀ C L e r',?_⟩
  intro n t
  have pc := (add_nonneg (a n).safe.start.le (mul_nonneg (p n) (a n).safe.growth)).trans (cf n)
  have cap : ∀ s ∈ Icc 0 (T n), M n+s*N n ≤ C := fun _ hs =>
    (add_le_add_right (mul_le_mul_of_nonneg_right hs.2 (a n).safe.growth) _).trans (cf n)
  exact (b.observed (init n) (unit n) (ph n) (bg n) (r n).evolution pc cap (off n)
    (center n) r' pr' t).trans (observed_mono b.pos (p n) pc (up n))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
