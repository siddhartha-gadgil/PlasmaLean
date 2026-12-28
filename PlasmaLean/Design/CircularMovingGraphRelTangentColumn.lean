/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentBall
public import PlasmaLean.Design.CircularMovingGraphRelTangentPatch

/-! # A column bound uniform in the width of the transverse strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


def kineticCarriers (L : ℝ) (f : Total) (x : Space) :=
  ∑ i, ∫ p in closedBall (0:Space) L, f (x,i,p) * carrierWeight i

def amount (T L : ℝ) (J : Set Space) (b : Space) (f : ℝ → Total) :=
  ∫ t in Ioc 0 T, ∫ x in J, kineticCarriers L (f t) (x+b)

theorem patch_compact (R z h : ℝ) : IsCompact (patch R z h) :=
  (isCompact_closedBall 0 R).inter_right (isClosed_le (by fun_prop) continuous_const)

variable {R K T z C : ℝ} {G : ℝ × ℝ → ℝ}

def column (T : ℝ) (J : Set Space) (n : Space) (G : ℝ × ℝ → ℝ) :=
  ∫ t in Ioc 0 T, ∫ x in J, G (t,⟪x,n⟫)

theorem column_int (m : Measurable G) (b : ∀ t s, ‖G (t,s)‖ ≤ C)
    {J : Set Space} (c : IsCompact J) (T : ℝ) (n : Space) :
    IntegrableOn (fun t => ∫ x in J, G (t,⟪x,n⟫)) (Ioc 0 T) := by
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact c.measure_lt_top⟩
  have u : Integrable (fun y : ℝ × Space => G (y.1,⟪y.2,n⟫))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict J)) :=
    (integrable_const C).mono' (m.comp (by fun_prop : Measurable
      (fun y : ℝ × Space => (y.1,⟪y.2,n⟫)))).aestronglyMeasurable
        (ae_of_all _ (fun _ => b _ _))
  exact u.integral_prod_left

theorem column_bound (a : Admits K n) (p : 0 ≤ h) (pos : ∀ y, 0 ≤ G y)
    (m : Measurable G) (b : ∀ t s, ‖G (t,s)‖ ≤ C) :
    column T (patch R z h) n G ≤ 2*h * column T (closedBall 0 (R+K)) n G := by
  obtain ⟨u,perp,hu,le⟩ := a
  unfold column
  rw [← integral_const_mul]
  refine integral_mono (column_int m b (patch_compact _ _ _) T n)
    ((column_int m b (isCompact_closedBall _ _) T n).const_mul _) ?_
  intro t
  have i := m.comp (show Measurable (fun x : Space => (t,⟪x,n⟫)) by fun_prop)
  refine in_patch hu le p (fun _ => pos _) i ?_ (fun x a => ?_)
  · have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (R+K))) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    exact (integrable_const C).mono' i.aestronglyMeasurable (ae_of_all _ (fun _ => b _ _))
  · simp [inner_add_left,real_inner_smul_left,perp]


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
