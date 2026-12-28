/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentEstimate
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Jointly measurable velocities on the realized histories -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem lipschitz {u : ℝ → Space} (h : Trajectory D a b u) :
    LipschitzWith ⟨SI.light,light_pos.le⟩ u := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq]
  rcases le_total s t with st|ts
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr st)]
    exact h.speed _ _ st
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr ts)]
  exact h.speed _ _ ts

theorem speed {u : ℝ → Space} (h : Trajectory D a b u) (t : ℝ) :
    ‖deriv u t‖ ≤ SI.light :=
  norm_deriv_le_of_lipschitz (lipschitz h)

theorem inactive {u : ℝ → Space} (h : Trajectory D a b u)
    (n : t ∉ Icc a b) : deriv u t = 0 := by
  rcases lt_or_ge t a with p|p
  · have z : u =ᶠ[𝓝 t] fun _ => u a :=
      (gt_mem_nhds p).mono fun _ j => h.waiting _ j.le
    rw [z.deriv_eq,deriv_const']
  have q : b < t := lt_of_not_ge (fun j => n ⟨p,j⟩)
  have z : u =ᶠ[𝓝 t] fun _ => u b :=
    (lt_mem_nhds q).mono fun _ j => h.removed _ j.le
  rw [z.deriv_eq,deriv_const']

theorem velocity (h : SpatialLaw D ρ S μ B E X) :
    Measurable (fun p : ℝ × Y => deriv (X p.2) p.1) := by
  let v (y : Y) : C(ℝ,Space) := ⟨X y,(h.motion y).continuous⟩
  have m : Measurable v := ContinuousMap.measurable_iff_eval.mpr
    (fun _ => h.joint.comp (measurable_const.prodMk measurable_id))
  have c : Continuous (Function.uncurry (fun z : C(ℝ,Space) => (z : ℝ → Space))) :=
    continuous_eval
  exact (measurable_deriv_with_param c).comp ((m.comp measurable_snd).prodMk measurable_fst)

def testVelocity (X : Y → ℝ → Space) (F : C(Space,Space)) (t : ℝ) (y : Y) :=
  ⟪F (X y t),deriv (X y) t⟫

def current (μ : Measure Y) (X : Y → ℝ → Space) (F : C(Space,Space)) (t : ℝ) :=
  ∫ y, testVelocity X F t y ∂μ

theorem test_meas (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space)) :
    Measurable (Function.uncurry (testVelocity X F)) :=
  meas_inner (F.continuous.measurable.comp h.joint) (velocity h)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
