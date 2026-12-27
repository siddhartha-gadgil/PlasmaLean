/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildCausal
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesPropagate

/-! # The six-species solution and its causal current for each field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field)

abbrev flights (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : History T) :=
  transport m q pm (E k p u) (B k p D u) r

theorem streams (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ⊤) (u : History T) :
    Streaming (flights m q pm k p D r u) :=
  ⟨transport_self m q pm _ _ _,transport_trans m q pm _ _ _,
    transport_continuous m q pm _ _ _ hr⟩

theorem jointly (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ⊤) :
    Joint (flights m q pm k p D r) T :=
  propagate_continuous m q pm k p D r hr

variable {F : ℝ → Total → Total} {K : ℝ≥0}
  (b : Gain F K T) (ρ : ℝ) (x₀ : Total)

def kinetic (u : History T) : ℝ → Total :=
  (solve b (streams m q pm k p D 1 ENNReal.one_ne_top u) p ρ x₀).choose

theorem kinetic_solves (u : History T) :
    Solves (flights m q pm k p D 1 u) ρ F x₀ T (kinetic m q pm k p D b ρ x₀ u) :=
  (solve b (streams m q pm k p D 1 ENNReal.one_ne_top u) p ρ x₀).choose_spec

def plasma (u : History T) : C(Window T,Total) :=
  track T (kinetic_solves m q pm k p D b ρ x₀ u).cont

theorem plasma_continuous : Continuous (plasma m q pm k p D b ρ x₀) :=
  continuous_tracks (fun _ => b) (streams m q pm k p D 1 ENNReal.one_ne_top)
    (b.joint.comp ((continuous_subtypeVal.comp continuous_snd.fst).prodMk continuous_snd.snd))
    (jointly m q pm k p D 1 ENNReal.one_ne_top) p (kinetic_solves m q pm k p D b ρ x₀)

theorem plasma_causal (t : Window T) (u v : History T)
    (e : ∀ s : Window T, s.val ≤ t.val → u s = v s) :
    plasma m q pm k p D b ρ x₀ u t = plasma m q pm k p D b ρ x₀ v t := by
  have s := kinetic_solves m q pm k p D b ρ x₀
  refine Solves.causal b (streams m q pm k p D 1 ENNReal.one_ne_top v)
    (s u) (s v) t.property (fun _ _ => rfl) ?_
  intro r hr w hw x
  let i : Window T := ⟨r,hr.1,hr.2.trans t.property.2⟩
  let j : Window T := ⟨w,hw.1,hw.2.trans t.property.2⟩
  exact DFunLike.congr_fun
    (propagate_causal m q pm k p D 1 (s := i) (t := j) e hr.2 hw.2) x

def response (u : History T) : Currents T :=
  ContinuousMap.comp ⟨current m q pm,(current m q pm).continuous⟩
    (plasma m q pm k p D b ρ x₀ u)

theorem response_continuous : Continuous (response m q pm k p D b ρ x₀) :=
  (ContinuousMap.continuous_postcomp ⟨current m q pm,(current m q pm).continuous⟩).comp
    (plasma_continuous m q pm k p D b ρ x₀)

theorem response_causal (t : Window T) (u v : History T)
    (e : ∀ s : Window T, s.val ≤ t.val → u s = v s) :
    response m q pm k p D b ρ x₀ u t = response m q pm k p D b ρ x₀ v t :=
  congrArg (current m q pm) (plasma_causal m q pm k p D b ρ x₀ t u v e)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
