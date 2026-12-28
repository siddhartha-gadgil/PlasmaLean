/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumWinding
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitActualCurrent
public import PlasmaLean.Design.CircularMovingGraphRelCapField

/-! # Simultaneous local limits of plasma currents, controls and Maxwell observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

/-- All data have one common extraction index. The untrimmed representatives
stay available for testing on every closed prefix below the limiting stop. -/
structure Sample (T : ℕ → ℝ) (f : ℕ → ℝ → Total) (S L C : ℝ) (a : ℕ → Space)
    (s : Sensors) (P : Parameters)
    (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (z : ℕ → ℕ)
    (g : Fin 6 → Spacetime → Space → ℝ) : Prop where
  mono : StrictMono z
  reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ T n
  cap : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f n t y = 0
  meas : ∀ i n, Measurable (Function.uncurry (F i n))
  integrable : ∀ i n, Integrable (Function.uncurry (F i n)) volume
  represents : ∀ i n, Represents (T n) i (f n) (Function.uncurry (F i n))
  out : ∀ i n x v, v ∉ closedBall 0 L → F i n x v = 0
  bound : ∀ i, LimitBox C (g i)
  tests : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L (centered F a z) g x
  allTimes : Throughout S L (centered F a z) g
  observations : Observations (volume.restrict (slab S)) P s L C (aligned T F a z) g
  regional : RegionalLimit (volume.restrict (slab S)) P s L
    (familyOf L (aligned T F a z)) (cellsOf L g)

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

def sourceMoment (m q : Fin 6 → ℝ) (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (t : ℝ) (x : Space) : Fiber :=
  ∫ y, cellsOf L g (WithLp.toLp 2 (t,x)) y • Species.weight m q y ∂Species.μ

theorem Sample.moments {T : ℕ → ℝ} {f : ℕ → ℝ → Total}
    (w : Sample T f S L C a s P' F z g) (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      Tendsto (fun n => current m q pm (f (z n) t) (a (z n) + x)) atTop
        (𝓝 (sourceMoment m q L g t x)) :=
  w.regional.aligned_current m q pm w.reach w.mono w.represents w.cap

variable {K₀ : Set Space} {l : ℝ} {j : Jet K₀ 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a₀ : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {C₀ : ℝ} {x : Rel.Kernel.Zone a₀ c 1}
    {y : Rel.Kernel.Zone a₀ c 0.9} {e : ℝ}

variable {T ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {src : ∀ n, Source (charges e) (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}

/-- Every stopped pulse gives simultaneous limits of all tested sources
and the Maxwell current on one translated subsequence. -/
theorem winding_sample (b : LaunchCap.Bounds v H C₀)
    {d P₀ R₀ Λ ε : ℕ → ℝ}
    {base : ℕ → Total} (init : ∀ n, Initialized v H x y e (d n) (M n) (P₀ n) (R₀ n) (Λ n) (base n) (u₀ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (bg : ∀ n t z, (D n).val t z =
      ∫ w, (k n).f (z-w) • (H ∘ Dilation.back (Λ n)) w)
    (r : ∀ n, Pulse (src n) h masses masses_pos (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (cf : ∀ n, M n+T n*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T n*N n)+N n ≤ C)
    (pl : 0 < L)
    (off : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    {T₀ : ℝ} (up : ∀ n, T n ≤ T₀) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ T n)
    (box : ∀ n, M n + T n*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P'.A)
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) (center : ℕ → Space) :
    ∃ F z g, Sample T f S L C center s P' F z g := by
  obtain ⟨F,u,j⟩ := winding_throughout b init unit ph bg r ct pr pd cf ca pl off up ps reach
  obtain ⟨z,hz,g,v,w,k⟩ := j center
  have o := Observations.throughout (c := center) r box fuel reach hz
    (fun i n => (u i n).1) (fun i n => (u i n).2.2.1) v w
  exact ⟨F,z,g,hz,reach,off,fun i n => (u i n).1,fun i n => (u i n).2.1,
    fun i n => (u i n).2.2.1,fun i n => (u i n).2.2.2,v,w,k,o,o.regional fast outer⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
