/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMean

/-! # The signed passage through a smooth spatial transition -/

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

def gate (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (u : Jet Phase) :=
  Jet.product (frequency y i) (scalar i χ) u

theorem gate_mem (a : u ∈ tests y i) (c : ContDiff ℝ ∞ χ) :
    gate y i χ u ∈ tests y i :=
  (Kinetic.closed y i).mul _ (scalar_mem y i c) _ a

def flow (i : Fin 4) (χ : Space → ℝ) (u : Jet Phase) (s : Phase) :=
  u.1 s * fderiv ℝ χ s.2.1 (SI.speed i s.2.2)

theorem gate_drift (s : Phase) :
    (gate y i χ u).2.1 s = χ s.2.1 * u.2.1 s + flow i χ u s := by
  simp [gate,Jet.product,Jet.bracket,scalar,flow]

def side (h : Space → ℝ) := {z : Book | 0 < h (z first).2.1}

theorem side_meas (a : Continuous h) :
    MeasurableSet[available start] (side h) := by
  have j : Measurable[available start] (fun z : Book => z first) :=
    (current_known _).mono (observed_le (by rw [instant_first]; exact start.property.1)) le_rfl
  exact (measurableSet_lt measurable_const (a.measurable.comp j.snd.fst))

theorem flow_int (d : Cuts.Regular D) (a : u ∈ tests y i)
    (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Measurable (flow i χ u) ∧ Integrable (flow i χ u) (occupied D y i 0 10) := by
  obtain ⟨_,m,k⟩ := regularity d a
  obtain ⟨_,f,j⟩ := regularity d (gate_mem a c)
  have w : Measurable (fun s : Phase => χ s.2.1) := c.continuous.measurable.comp measurable_snd.fst
  have b (s : Phase) : ‖χ s.2.1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (q _).1]
    exact (q _).2
  have e : flow i χ u = fun s => (gate y i χ u).2.1 s - χ s.2.1 * u.2.1 s :=
    funext fun s => by rw [gate_drift,add_sub_cancel_left]
  rw [e]
  exact ⟨f.sub (w.mul m),j.sub (k.bdd_mul w.aestronglyMeasurable (ae_of_all _ b))⟩

def charge (y : SI.System W) (i : Fin 4) (χ h : Space → ℝ) (u : Jet Phase) (z : Book) :=
  delta (gate y i χ u) z - (side h).indicator (delta u) z +
    along (flow i χ u) 0 10 z

theorem charge_mean (d : Cuts.Regular D) (p : Process D y i P)
    (a : u ∈ tests y i) (l : Continuous h) (c : ContDiff ℝ ∞ χ)
    (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Integrable (charge y i χ h u) P ∧
    (∫ z, charge y i χ h u z ∂P) = ∫ s, flow i χ u s ∂occupied D y i 0 10 := by
  have j := gate_mem a c
  obtain ⟨f,g⟩ := flow_int d a c q
  have m : MeasurableSet (side h) := available.le _ _ (side_meas l)
  have x := delta_int p j
  have e := (delta_int p a).indicator m
  have b := along_int p f g
  refine ⟨(x.sub e).add b,?_⟩
  have z := delta_mean p j (A:=univ) MeasurableSet.univ
  rw [setIntegral_univ] at z
  unfold charge
  rw [integral_add (x.sub' e) b,integral_sub x e,integral_indicator m,
    z,delta_mean p a (side_meas l),sub_zero,zero_add,signed_mean d p f g]

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
