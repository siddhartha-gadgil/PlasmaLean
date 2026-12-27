/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFuelRotate
public import PlasmaLean.Design.CircularMovingGraphRelFiberSafe

/-! # Ceilings for locally reacting fuel and the full six-species gain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {S : Set (Fin 6)} {T ρ C M N P : ℝ} {K : ℝ≥0}

def Ceiling (S : Set (Fin 6)) (C : ℝ) (w : RelFiber.Fiber 1) :=
  ∀ᵐ y ∂Species.μ, y.1 ∈ S → w y ∈ Icc 0 C

theorem Capped.fiber {u : Total} (b : Capped S C u) :
    ∀ᵐ x, Ceiling S C (RelFiber.curry ENNReal.one_ne_top u x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod b,RelFiber.curry_ae ENNReal.one_ne_top u] with x a c
  filter_upwards [a,c] with y h e j
  rw [e]
  exact h j

def FiberConsumes (S : Set (Fin 6)) (C T ρ M N : ℝ)
    (G : ℝ → RelFiber.Fiber 1 → RelFiber.Fiber 1) :=
  ∀ t ∈ Icc 0 T, ∀ u, Box (M+t*N) u → Ceiling S C u → Ceiling S (ρ*C) (G t u)

variable {G : ℝ → RelFiber.Fiber 1 → RelFiber.Fiber 1}
    (c : Continuous (fun y : ℝ × RelFiber.Fiber 1 => G y.1 y.2))
    (l : ∀ t, LipschitzWith K (G t)) (z : ∀ t, G t 0 = 0)

theorem FiberConsumes.lift (h : FiberConsumes S C T ρ M N G) :
    Consumes S C T ρ M N (RelFiber.lift ENNReal.one_ne_top c l z) := by
  intro t ht x e b
  unfold Capped
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · simp only [imp_iff_not_or]
    exact (measurable_marked S).compl.union
      (measurableSet_Icc.preimage (Lp.stronglyMeasurable _).measurable)
  filter_upwards [RelFiber.curry_box ENNReal.one_ne_top e,b.fiber,
    RelFiber.lift_ae ENNReal.one_ne_top c l z t x] with u d j i
  filter_upwards [h t ht _ d j,i] with y a w g
  rw [← w]
  exact a g

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
