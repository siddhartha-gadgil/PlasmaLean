/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCurrent
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchRun

/-! # Variable pulse lengths on a common translated time prefix -/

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

/-- Restrict a kinetic representative to any common time prefix. -/
theorem representative_prefix (le : ∀ n, S ≤ T n)
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (i : Fin 6) (n : ℕ) :
    Mild.Pulse.Represents S i (f n) (Function.uncurry (F i n)) :=
  ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (le n)) le_rfl) (ri i n)

/-- Variable final times and moving centers may use the same sensor and
fuel ceilings, imposed on the common time prefix. -/
theorem Observations.run
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + S*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (le : ∀ n, S ≤ T n) (sub : K ⊆ Mild.Pulse.slab S)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (v : ∀ i, Mild.Pulse.LimitBox C (g i) ∧ Mild.Pulse.Convergent K L (centered F c z i) (g i)) :
    Observations (volume.restrict K) P s L C (centered F c z) g := by
  have mk : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have j (i n) : Measurable (Function.uncurry (centered F c z i n)) := by
    have d : Continuous (Mild.Pulse.move (c (z n))) := continuous_id.add continuous_const
    exact (mf i (z n)).comp ((d.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨j,fun i => (v i).1.1,?_,?_,?_,fun i => (v i).2.1⟩
  · intro i n
    apply translated_ae (c (z n)) sub
      (Q := fun y => F i (z n) y.1 y.2 ∈ Icc 0 s.v.M)
    apply representative_ceiling (representative_prefix le ri i (z n))
      (mf i (z n)) _ mk (Subset.refl _) L
    intro t d
    have a₀ : t ∈ Icc 0 (T (z n)) := ⟨d.1,d.2.trans (le (z n))⟩
    have b := ((r (z n)).evolution.box t a₀).mono
      ((add_le_add_right (mul_le_mul_of_nonneg_right d.2 (a (z n)).safe.growth) _).trans
        (box (z n)))
    filter_upwards [Measure.ae_ae_of_ae_prod b] with x y
    exact species_ae y i
  · intro i e n
    apply translated_ae (c (z n)) sub
      (Q := fun y => F i (z n) y.1 y.2 ∈ Icc 0 P.A)
    apply representative_ceiling (representative_prefix le ri i (z n))
      (mf i (z n)) _ mk (Subset.refl _) L
    intro t d
    have a₀ : t ∈ Icc 0 (T (z n)) := ⟨d.1,d.2.trans (le (z n))⟩
    filter_upwards [Measure.ae_ae_of_ae_prod ((r (z n)).fuel t a₀)] with x y
    filter_upwards [species_ae y i] with l m
    exact ⟨(m e).1,(m e).2.trans (fuel (z n))⟩
  intro i
  filter_upwards with y
  have d := (v i).1.2 y.1 y.2
  rw [Real.norm_of_nonneg d.1]
  exact d.2

/-- The same prefix gives the actual center-shifted cells for the a.e.
current statement and all iterated weak source integrals. -/
theorem run_eq (le : ∀ n, S ≤ T n)
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (cap : ∀ n t, t ∈ Icc 0 (T n) →
      ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (c : ℕ → Space) (z : ℕ → ℕ) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      familyOf L (centered F c z) n (WithLp.toLp 2 (t,x)) =
        atPoint (f (z n) t) (x + c (z n)) :=
  centered_eq (representative_prefix le ri)
    (fun i t d => cap i t ⟨d.1,d.2.trans (le i)⟩) c z n

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
