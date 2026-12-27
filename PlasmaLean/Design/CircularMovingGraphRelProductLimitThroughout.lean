/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitAligned

/-! # All kinetic observations on the common exhausted pulse slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)
open Mild.Pulse (XP)
open MaxwellGroup

variable {K : Set Spacetime} {S L C : ℝ} {T : ℕ → ℝ} {s : Sensors} {P : Parameters}
    {q m : Fin 6 → ℝ} {ρ M N Q R δ : ℕ → ℝ} {G : ℕ → ℝ → Mild.Cell → Mild.Cell}
    {a : ∀ n, Mild.Source q (T n) (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {z : ℕ → ℕ}
    {c : ℕ → Space}

/-- Bounds and all tested limits on the entire exhausted slab. Each
density is defined by zero after its own endpoint, and the limit uses
the common momentum stop. -/
theorem Observations.throughout_of_caps
    (bound : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t))
    (reach : ∀ d < S, ∀ᶠ n in atTop, d ≤ T n) (hz : StrictMono z)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (v : ∀ i, Mild.Pulse.LimitBox C (g i))
    (w : ∀ᵐ x ∂volume.restrict (Mild.Pulse.slab S), Mild.Pulse.TestsAt L (centered F c z) g x) :
    Observations (volume.restrict (Mild.Pulse.slab S)) P s L C (aligned T F c z) g := by
  have j (i n) : Measurable (Function.uncurry (aligned T F c z i n)) := by
    have d : Continuous (Mild.Pulse.move (c (z n))) := continuous_id.add continuous_const
    exact (during_meas (mf i (z n)) (T (z n))).comp
      ((d.measurable.comp measurable_fst).prodMk measurable_snd)
  have b {B : ℝ} (i : Fin 6) (n : ℕ) (p : 0 ≤ B)
      (a : ∀ t ∈ Icc 0 (T (z n)), ∀ᵐ x : Space, ∀ᵐ v : Space, f (z n) t (x,i,v) ∈ Icc 0 B) :
      ∀ᵐ y ∂(volume.restrict (Mild.Pulse.slab S)).prod (Average.ν L),
        aligned T F c z i n y.1 y.2 ∈ Icc 0 B := by
    have d := during_bound (ri i (z n)) (mf i (z n)) p a L
    have mp := (measurePreserving_add_right volume (Mild.Pulse.offset (c (z n)))).prod
      (MeasurePreserving.id (Average.ν L))
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_of_ae (mp.quasiMeasurePreserving.ae d)
  refine ⟨j,fun i => (v i).1,?_,?_,?_,fun i =>
    (aligned_tests reach hz w).mono fun _ g => g i⟩
  · intro i n
    apply b i n s.v.mp
    intro t d
    have l := bound (z n) t d
    filter_upwards [Measure.ae_ae_of_ae_prod l] with x y
    exact species_ae y i
  · intro i e n
    apply b i n P.hA
    intro t d
    filter_upwards [Measure.ae_ae_of_ae_prod (fuel (z n) t d)] with x y
    filter_upwards [species_ae y i] with l m
    exact m e
  intro i
  filter_upwards with y
  have d := (v i).2 y.1 y.2
  rw [Real.norm_of_nonneg d.1]
  exact d.2

theorem Observations.throughout
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T n*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (reach : ∀ d < S, ∀ᶠ n in atTop, d ≤ T n) (hz : StrictMono z)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (v : ∀ i, Mild.Pulse.LimitBox C (g i))
    (w : ∀ᵐ x ∂volume.restrict (Mild.Pulse.slab S), Mild.Pulse.TestsAt L (centered F c z) g x) :
    Observations (volume.restrict (Mild.Pulse.slab S)) P s L C (aligned T F c z) g := by
  apply Observations.throughout_of_caps _ _ reach hz mf ri v w
  · intro n t ht
    exact ((r n).evolution.box t ht).mono
      ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (a n).safe.growth) _).trans (box n))
  intro n t ht
  filter_upwards [(r n).fuel t ht] with y b i
  exact ⟨(b i).1,(b i).2.trans (fuel n)⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
