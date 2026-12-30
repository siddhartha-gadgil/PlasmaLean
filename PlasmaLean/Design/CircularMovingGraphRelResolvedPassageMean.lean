/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTransfer
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSurvival

/-! # Signed occupation and a martingale on each side at entry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

theorem signed_mean (d : Cuts.Regular D) (p : Process D y i P)
    (m : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    (∫ z, along g 0 10 z ∂P) = ∫ s, g s ∂occupied D y i 0 10 := by
  let a := Maximal.gain g
  let b := Maximal.gain (-g)
  have eq (s : Phase) : a s - b s = g s := by
    simp only [a,b,Maximal.gain,Pi.neg_apply]
    grind
  have ia : Integrable a (occupied D y i 0 10) := k.pos_part
  have ib : Integrable b (occupied D y i 0 10) := k.neg.pos_part
  have f := gain_meas m
  have e := gain_meas m.neg
  calc
    _ = ∫ z, along a 0 10 z - along b 0 10 z ∂P := by
      apply integral_congr_ae
      filter_upwards [(p.integrable a f ia).1,(p.integrable b e ib).1] with z ha hb
      rw [along,along,along,← integral_sub (ha.mono_set inter_subset_right)
        (hb.mono_set inter_subset_right)]
      exact integral_congr_ae (ae_of_all _ fun _ => (eq _).symm)
    _ = _ := by
      rw [integral_sub (along_int p f ia) (along_int p e ib)]
      rw [expectation d p m k,expectation d p m.neg k.neg,← integral_sub ia ib]
      exact integral_congr_ae (ae_of_all _ eq)

def delta (u : Jet Phase) (z : Book) :=
  realCorrected u stop z - realCorrected u start z

theorem delta_int (p : Process D y i P) (j : u ∈ tests y i) : Integrable (delta u) P :=
  ((p.equation u j).1.integrable stop).sub ((p.equation u j).1.integrable start)

theorem delta_mean (p : Process D y i P) (j : u ∈ tests y i)
    {A : Set Book} (m : MeasurableSet[available start] A) :
    (∫ z in A, delta u z ∂P) = 0 := by
  have := p.finite
  have h := (p.equation u j).1
  have a : start ≤ stop := by change (0:ℝ) ≤ 10; norm_num
  unfold delta
  rw [integral_sub (h.integrable stop).integrableOn
    (h.integrable start).integrableOn,h.setIntegral_eq a m,sub_self]

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
