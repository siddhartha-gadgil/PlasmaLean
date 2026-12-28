/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsLimit

/-! # Integrating the action on the actual spacetime slab -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

theorem slab_int {f : ℝ → Space → ℝ} {b : ℝ} (d : Regular D)
    (m : Measurable (Function.uncurry f))
    (k : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, ‖f t x‖ ≤ b) :
    Integrable (Function.uncurry f) (Clock.slab D 0 10) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.bd.measure_lt_top.ne
  unfold Clock.slab
  apply (integrable_const b).mono' m.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le m.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact k t ⟨ht.1.le,ht.2⟩

/-- All the currents of smooth weights have compact occupation inside
the same observation domain. Valid even for nonradial weights. -/
def Enclosed (D : Set Space) (y : SI.System W) (i : Fin 4) :=
  D.Nonempty ∧ ∀ w, ∃ A, Clock.Window D W A (flow y i w)

theorem Enclosed.data (l : Enclosed D y i) (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    ∃ A M, Action.Data D W A M ((y.u i).moment h) (transfer y i h) (flow y i h) := by
  obtain ⟨A,c⟩ := l.2 h
  exact ⟨A,exists_data l.1 c a n⟩

theorem Enclosed.integrable (l : Enclosed D y i)
    (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Integrable (Function.uncurry ((y.u i).moment h)) (Clock.slab D 0 10) := by
  obtain ⟨_,_,e⟩ := l.data a n
  exact slab_int e.region.reg e.density (fun t ht => e.bound ht)

theorem Enclosed.integrable_contribution (l : Enclosed D y i)
    (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Integrable (Function.uncurry (contribution y i h)) (Clock.slab D 0 10) := by
  obtain ⟨_,_,e⟩ := l.data a n
  exact slab_int e.region.reg e.kinetic_meas (fun t ht => e.kinetic_cap ht)

def Segments.action (a : Segments D y i w v δ) :=
  ∫ p, ‖pathSpeed a.X p‖^2 ∂Current.slab a.μ 10

theorem Segments.integral (u : Segments D y i w v δ) (l : Enclosed D y i)
    (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) :
    u.action = ∫ z, (Function.uncurry (contribution y i w)) z ∂Clock.slab D 0 10 := by
  obtain ⟨_,_,e⟩ := l.data a n
  rw [action,e.action_eq u.lift.paths u.lift.current u.lift.action,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10),
    Clock.slab,integral_prod _ (l.integrable_contribution a n)]
  rfl

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
