/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBill
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageBridge

/-! # Smooth observations and their sharp-side limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

def observe (χ : Space → ℝ) (z : Book) (t : ℝ) :=
  χ (particlePosition z t)

theorem observe_weight {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Weight (observe χ) :=
  ⟨c.continuous.measurable.comp recovered_meas.snd.fst,fun _ _ => q _⟩

theorem observe_eq (d : Cuts.Regular D) (p : Process D y i P) (t : u ∈ tests y i)
    {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    (∫ z, bill u (observe χ) (observe χ) z ∂P) =
      ∫ s, flow i χ u s ∂Kinetic.occupied D y i 0 10 := by
  rw [← (charge_mean d p t (h := fun _ => 0) continuous_const c q).2]
  apply integral_congr_ae
  filter_upwards [charge_eq d p t (fun _ => 0) c q,p.histories] with z e a
  have l := a.2.1 last
  have f := a.2.1 first
  rw [instant_last] at l
  rw [instant_first] at f
  simp [e,bill,integrate,observe,particlePosition,slab,along,gap,label,Passage.side,l,f]

theorem smooth_limit (d : Cuts.Regular D) (a : Cuts.Regular A) (p : Process D y i P)
    (t : u ∈ tests y i) (j : admissible D y i u)
    {χ : ℕ → Space → ℝ} (c : ∀ n, ContDiff ℝ ∞ (χ n)) (q : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (l : ∀ x ∉ frontier A, Tendsto (fun n => χ n x) atTop
        (𝓝 (A.indicator (fun _ => (1:ℝ)) x))) :
    Tendsto (fun n => ∫ s, flow i (χ n) u s ∂Kinetic.occupied D y i 0 10) atTop
      (𝓝 (∫ z, bill u (side A) (side A) z ∂P)) := by
  have w : ∀ n, Weight (observe (χ n)) := fun n => observe_weight (c n) (q n)
  have k : ∀ n, (∫ s, flow i (χ n) u s ∂Kinetic.occupied D y i 0 10) =
      ∫ z, bill u (observe (χ n)) (observe (χ n)) z ∂P :=
    fun n => (observe_eq d p t (c n) (q n)).symm
  simp only [k]
  apply bill_limit d p t j w w
  · exact (avoid a p (t:=0) (by norm_num [I])).mono fun _ k => l _ k
  · exact (avoid a p (t:=10) (by norm_num [I])).mono fun _ k => l _ k
  exact (clear a p).mono fun _ r => r.mono fun _ k => l _ k

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
