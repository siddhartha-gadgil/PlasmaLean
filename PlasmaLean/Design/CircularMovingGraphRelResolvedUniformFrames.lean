/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatBulk
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumRepresentative

/-! # Aligned representatives without any angular compactness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

/-- Keep the actual kinetic histories and their phase bounds. A weak
limit for angular observables is unnecessary for radial comparisons. -/
structure Frames (T : ℕ → ℝ) (f : ℕ → ℝ → Total) (S L : ℝ) (a : ℕ → Space)
    (s : Sensors) (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (z : ℕ → ℕ) : Prop where
  mono : StrictMono z
  reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ T n
  cap : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f n t y = 0
  represents : ∀ i n, Represents (T n) i (f n) (Function.uncurry (F i n))
  joint : ∀ i n, Measurable (Function.uncurry (aligned T F a z i n))
  box : ∀ i n, ∀ᵐ y ∂Discrepancy.phase S L, aligned T F a z i n y.1 y.2 ∈ Icc 0 s.v.M

theorem frames {T : ℕ → ℝ} {f : ℕ → ℝ → Total} {S L : ℝ} (c : ℕ → Space) (s : Sensors)
    (cont : ∀ n, Continuous (f n)) (reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ T n)
    (cap : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (bound : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂ν, f n t y ∈ Icc 0 s.v.M) :
    ∃ F, Frames T f S L c s F id := by
  choose Y my _ ri₀ using fun i n => path_representative (cont n) (T n) i
  let F := fun i n => Function.curry (Y i n)
  have mf (i n) : Measurable (Function.uncurry (F i n)) := my i n
  have ri (i n) : Represents (T n) i (f n) (Function.uncurry (F i n)) := ri₀ i n
  let z := @id ℕ
  have j (i n) : Measurable (Function.uncurry (aligned T F c z i n)) := by
    have d : Continuous (Pulse.move (c (z n))) := continuous_id.add continuous_const
    exact (during_meas (mf i (z n)) (T (z n))).comp
      ((d.measurable.comp measurable_fst).prodMk measurable_snd)
  have b {B : ℝ} (i : Fin 6) (n : ℕ) (p : 0 ≤ B)
      (a : ∀ t ∈ Icc 0 (T (z n)), ∀ᵐ x : Space, ∀ᵐ v : Space, f (z n) t (x,i,v) ∈ Icc 0 B) :
      ∀ᵐ y ∂(volume.restrict (Pulse.slab S)).prod (Average.ν L),
        aligned T F c z i n y.1 y.2 ∈ Icc 0 B := by
    have d := during_bound (ri i (z n)) (mf i (z n)) p a L
    have mp := (measurePreserving_add_right volume (Pulse.offset (c (z n)))).prod
      (MeasurePreserving.id (Average.ν L))
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_of_ae (mp.quasiMeasurePreserving.ae d)
  refine ⟨F,strictMono_id,reach,cap,ri,j,?_⟩
  intro i n
  apply b i n s.v.mp
  intro t d
  have l := bound (z n) t d
  filter_upwards [Measure.ae_ae_of_ae_prod l] with x y
  exact species_ae y i

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
