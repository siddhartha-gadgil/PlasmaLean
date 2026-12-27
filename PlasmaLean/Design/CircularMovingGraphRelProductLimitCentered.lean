/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitMove

/-! # The six translated observations on one pulse subsequence -/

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

variable {K : Set Spacetime} {T L C : ℝ} {s : Sensors} {P : Parameters}
    {q m : Fin 6 → ℝ} {ρ M N Q R δ : ℕ → ℝ} {G : ℕ → ℝ → Mild.Cell → Mild.Cell}
    {a : ∀ n, Mild.Source q T (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {z : ℕ → ℕ}
    {c : ℕ → Space}

/-- The data after centering each source on its own observation patch. -/
def centered (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (c : ℕ → Space)
    (z : ℕ → ℕ) (i : Fin 6) (n : ℕ) (x : Spacetime) :=
  F i (z n) (Mild.Pulse.move (c (z n)) x)

/-- Sharp ceilings from the original pulse apply to any translated
representative. Translations may depend on the subsequence index. -/
theorem Observations.moving
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (sub : K ⊆ Mild.Pulse.slab T)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents T i (f n) (Function.uncurry (F i n)))
    (v : ∀ i, Mild.Pulse.LimitBox C (g i) ∧ Mild.Pulse.Convergent K L (centered F c z i) (g i)) :
    Observations (volume.restrict K) P s L C (centered F c z) g := by
  have mk : MeasurableSet (Mild.Pulse.slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have j (i n) : Measurable (Function.uncurry (centered F c z i n)) := by
    have d : Continuous (Mild.Pulse.move (c (z n))) := continuous_id.add continuous_const
    exact (mf i (z n)).comp ((d.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨j,fun i => (v i).1.1,?_,?_,?_,fun i => (v i).2.1⟩
  · intro i n
    apply translated_ae (c (z n)) sub
      (Q := fun y => F i (z n) y.1 y.2 ∈ Icc 0 s.v.M)
    apply representative_ceiling (ri i (z n)) (mf i (z n)) _ mk (Subset.refl _) L
    intro t d
    have b := ((r (z n)).evolution.box t d).mono
      ((add_le_add_right (mul_le_mul_of_nonneg_right d.2 (a (z n)).safe.growth) _).trans
        (box (z n)))
    filter_upwards [Measure.ae_ae_of_ae_prod b] with x y
    exact species_ae y i
  · intro i e n
    apply translated_ae (c (z n)) sub
      (Q := fun y => F i (z n) y.1 y.2 ∈ Icc 0 P.A)
    apply representative_ceiling (ri i (z n)) (mf i (z n)) _ mk (Subset.refl _) L
    intro t d
    filter_upwards [Measure.ae_ae_of_ae_prod ((r (z n)).fuel t d)] with x y
    filter_upwards [species_ae y i] with l m
    exact ⟨(m e).1,(m e).2.trans (fuel (z n))⟩
  intro i
  filter_upwards with y
  have d := (v i).1.2 y.1 y.2
  rw [Real.norm_of_nonneg d.1]
  exact d.2

/-- Moving frame version of the cell identification needed for patch
integrals of the full law and the physical cooling loss. -/
theorem centered_eq
    (ri : ∀ i n, Mild.Pulse.Represents T i (f n) (Function.uncurry (F i n)))
    (cap : ∀ n t, t ∈ Icc 0 T →
      ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (c : ℕ → Space) (z : ℕ → ℕ) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      familyOf L (centered F c z) n (WithLp.toLp 2 (t,x)) =
        atPoint (f (z n) t) (x + c (z n)) :=
  translated_pulse_cell (fun i => ri i (z n)) (cap (z n)) (c (z n))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
