/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSISpatial

/-! # One kinetic pulse test at all sufficiently large scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

/-- Input fields before choosing the observation. Fast helium enters Gauss
and has a separate number density from the slow helium in the thermometer. -/
structure Input (W : Set Space) where
  thermal : System W
  powers : Powers
  fast : ℝ → Space → ℝ

variable {W A O : Set Space} {a : Preparation} {c R H ε : ℝ}
  {z : Zone a c 1} {w : Zone a c 0.9}

def Input.state (d : Input W) : State :=
  ⟨d.thermal.meter,d.fast,d.thermal.E,d.thermal.signals d.powers⟩

structure Input.Valid (d : Input W) (z : Zone a c 1) (w : Zone a c 0.9)
    (A O : Set Space) (R H ε : ℝ) : Prop where
  gauss : Gauss W 10 ε d.state.charge d.thermal.E
  reactions : d.thermal.Sources d.powers
  uniform : d.thermal.Uniform d.powers H
  locality : d.thermal.Locality d.powers z w A O R

/-- The bound and the geometry precede the kinetic data. A single measurement
operation treats the entire class indexed by Z, including electric projection. -/
def KineticTest (z : Zone a c 1) (w : Zone a c 0.9) (A O W : Set Space)
    (R : ℝ) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ u v : ℝ, 0 < u ∧ u < v ∧
    ∀ H : ℝ, ∀ᶠ L : ℝ in atTop, ∃ E U k,
      ∃ n : Observes A O W B u v L E U,
      let D := Dilation.back L ⁻¹' W
      let I := Dilation.back L ⁻¹' A
      let J := Dilation.back L ⁻¹' O
      Grid E D k ∧ cthickening R J ⊆ E ∧
      ∀ {ε : ℝ} {Z : Type} (s : Z → Input D),
        (∀ i, (s i).Valid z w I J R H ε) → ∀ p : Plant, p.Safe →
        ∃ o : Observation U D 10 ε Z, ∀ i,
          o.solves i ∧ o.charge i = (s i).state.charge ∧ o.field i = (s i).thermal.E ∧
          Passed n.cuts (s i).state.signals (s i).thermal.meter k L
            (Cuts.electric U ε (s i).state.charge) (o.history i) ∧ o.kinetics.Matches (o.history i)

theorem test {ha : a.Sharp} (q : PairTest ha z w A O W R) (op : IsOpen W) :
    KineticTest z w A O W R := by
  obtain ⟨B,b,ba,u,v,M,pu,uv,_,m⟩ := q
  refine ⟨B,b,ba,u,v,pu,uv,fun H => ?_⟩
  filter_upwards [m _ (le_max_left M (System.envelope H))] with L h
  obtain ⟨E,U,bad,k,n,tube,grid,sub,obs⟩ := h
  refine ⟨E,U,k,n,grid,sub,?_⟩
  intro ε Z s e
  apply obs (fun i => (s i).state) (fun i => (e i).gauss)
  intro i
  have c : Continuous (Dilation.back L) := by unfold Dilation.back; fun_prop
  have a : R ≤ R+2 := by linarith
  exact System.spatial (e i).locality (e i).uniform (e i).reactions ha
    n.cuts.reg_A.op.measurableSet n.cuts.reg_O.op.measurableSet
    (op.preimage c).measurableSet (subset_closure.trans n.wall)
    n.cuts.reg_E.bd.measure_lt_top.ne ⟨tube.measurable,
      (cthickening_mono a _).trans tube.inner,(cthickening_mono a _).trans tube.outer⟩
    (le_max_right _ _)

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
