/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortDetector
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMartingale

/-! # The velocity detector is predictable -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

def reading (g : Phase → ℝ) (z : Kinetic.Book) (n j : ℕ) :=
  g (travel z (Kinetic.instant (tick n j)))

def near (B : Set Space) (z : Kinetic.Book) (n j : ℕ) : Prop :=
  particlePosition z (Kinetic.instant (tick n j)) ∈ B

def active (B : Set Space) (g : Phase → ℝ) (n j : ℕ) : Set Kinetic.Book :=
  {z | armed (reading g z n) (near B z n) j}

theorem adapted (m : MeasurableSet B) (k : Measurable g) (p : Process D Y i P)
    (l : j ≤ 10*(n+1)) :
    MeasurableSet[available (sampleInstant (tick n j))] (active B g n j) := by
  have a (j : ℕ) : MeasurableSet[available (sampleInstant (tick n j))]
      {z | near B z n j} :=
    m.preimage (p.adapted (sampleInstant (tick n j))).measurable.snd.fst
  have b (j : ℕ) (r : ℝ) : MeasurableSet[available (sampleInstant (tick n j))]
      {z | reading g z n j = r} :=
    (measurableSet_singleton r).preimage
      (k.comp (p.adapted (sampleInstant (tick n j))).measurable)
  induction j with
  | zero => exact (a 0).inter (b 0 1)
  | succ j ih =>
    have u : sampleInstant (tick n j) ≤ sampleInstant (tick n (j+1)) :=
      instant_le.mpr (tick_step (j:=j) l).1
    have h := available.mono u _ (ih (Nat.le_of_succ_le l))
    exact (a _).inter ((b _ 1).union (h.inter (b _ 0).compl))

def centeredStep (B : Set Space) (u : Jet Phase) (n j : ℕ) :=
  (active B u.1 n j).indicator (realCorrected u (sampleInstant (tick n (j+1))) -
    realCorrected u (sampleInstant (tick n j)))

theorem fair (m : MeasurableSet B) (k : Measurable u.1) (p : Process D Y i P)
    (h : u ∈ tests Y i) (l : j < 10*(n+1)) :
    Integrable (centeredStep B u n j) P ∧ (∫ z, centeredStep B u n j z ∂P) = 0 := by
  have := p.finite
  have v := adapted m k p l.le
  have w := available.le _ _ v
  have r := (p.equation u h).1
  have y := r.integrable (sampleInstant (tick n (j+1)))
  have x := r.integrable (sampleInstant (tick n j))
  have a : sampleInstant (tick n j) ≤ sampleInstant (tick n (j+1)) :=
    instant_le.mpr (tick_step (j:=j) l).1
  rw [centeredStep,integral_indicator w]
  simp only [Pi.sub_apply]
  rw [integral_sub y.integrableOn x.integrableOn,r.setIntegral_eq a v,sub_self]
  exact ⟨(y.sub x).indicator w,rfl⟩

def centeredSum (B : Set Space) (u : Jet Phase) (n : ℕ) (z : Kinetic.Book) :=
  ∑ j ∈ Finset.range (10*(n+1)), centeredStep B u n j z

theorem fair_sum (m : MeasurableSet B) (k : Measurable u.1) (p : Process D Y i P)
    (h : u ∈ tests Y i) (n : ℕ) :
    Integrable (centeredSum B u n) P ∧ (∫ z, centeredSum B u n z ∂P) = 0 := by
  have r (j : ℕ) (l : j ∈ Finset.range (10*(n+1))) :=
    fair m k p h (j:=j) (Finset.mem_range.mp l)
  exact ⟨integrable_finsetSum _ (fun j l => (r j l).1),
    (integral_finsetSum _ (fun j l => (r j l).1)).trans
      (Finset.sum_eq_zero fun j l => (r j l).2)⟩

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
