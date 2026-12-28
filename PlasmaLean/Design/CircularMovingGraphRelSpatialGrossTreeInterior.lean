/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFullSlice

/-! # Actual two-sided derivative and velocity laws at each interior time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {u₀ : Tree.Path D}

theorem RegularPaths.kineticAt (p : RegularPaths D y i h R) (j : t ∈ Ioo (0 : ℝ) 10) :
    KinematicAt R i t := by
  filter_upwards [p.fixed t j,p.onCap] with u k a
  intro _
  rw [momentum,k.1.deriv,speed_invert (a.support t).1]
  exact k.1

theorem RegularPaths.interiorPhase (p : RegularPaths D y i h R) (l : Enclosed D y i)
    (j : t ∈ Ioo (0 : ℝ) 10) : PhaseAt D y i h R t := by
  intro U m
  rw [← p.all_slices l (Ioo_subset_Icc_self j) U m]
  apply measure_congr
  filter_upwards [p.fixed t j] with u k
  apply and_congr_right
  intro b
  rw [jointPoint,carried_eq i b k.1]
  rfl

def state (i : Fin 4) (z : ℝ × Tree.Path D) : Event × Mark :=
  ((z.1,walk z.2 z.1),i,carried i z.2 z.1)

theorem state_meas (D : Set Space) (i : Fin 4) : Measurable (state (D:=D) i) :=
  (measurable_fst.prodMk (walk_meas D)).prodMk (measurable_const.prodMk (carried_meas D i))

theorem Microscopic.carried_eq_ae (p : Microscopic D y i h R) :
    (fun z : ℝ × Tree.Path D => carried i z.2 z.1) =ᵐ[alive R]
      (fun z => momentum i z.2 z.1) := by
  have := p.paths.finite
  have m := living_measurable (observable (D:=D)).begins observable.ends
  change ∀ᵐ z ∂alive R, carried i z.2 z.1 = momentum i z.2 z.1
  rw [alive,Action.population,ae_restrict_iff' m,Current.slab]
  apply (Measure.ae_prod_iff_ae_ae (m.imp
    (measurableSet_eq_fun (carried_meas D i) p.measurable))).mpr
  filter_upwards [p.byTime] with t k
  filter_upwards [k] with u j
  intro g
  exact carried_eq i g (j g)

theorem Microscopic.carried_occupation (p : Microscopic D y i h R) :
    (alive R).map (state i) = phaseLaw D (cloud y i h) := by
  rw [← p.marked]
  apply Measure.map_congr
  filter_upwards [p.carried_eq_ae] with z w
  change carried i z.2 z.1 = momentum i z.2 z.1 at w
  rw [state,Tree.marked,w]


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
