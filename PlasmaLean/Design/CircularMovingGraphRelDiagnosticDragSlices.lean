/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragDensity

/-! # Exact physical threshold counts over a protected volume -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {τ b c Λ k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {D : Set Space}
    {E F : Space → Draw → ℝ → ℝ}

open scoped Classical in
def piece (d : Device τ b) (Λ k u v : ℝ) (w : Space) :=
  if w ∈ central d Λ k then u else v

def exactField (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (Λ k t σ j l : ℝ) :=
  piece d Λ k (perfect_signal x k t σ j l) (perfect_signal y k t σ j l)

theorem piece_finite {u v : ℝ} (m : 0 < volume.real D) :
    IntegrableOn (piece d Λ k u v) D := by
  classical
  have pos := ENNReal.toReal_pos_iff.mp m
  let : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact pos.2⟩
  have f : Measurable (piece d Λ k u v) :=
    Measurable.ite measurable_central measurable_const measurable_const
  apply Integrable.of_bound f.aestronglyMeasurable (max ‖u‖ ‖v‖)
  filter_upwards with w
  unfold piece
  split
  · exact le_max_left _ _
  exact le_max_right _ _

theorem slices {σ j l h : ℝ} (pk : 0 < k) (p : 0 < σ) (q : 0 < j)
    (r : 0 < l) (s : l < h) (z : h ≤ 1700)
    (u : t/k ∈ Icc (σ * cross j 6100 l) 10) (m : 0 < volume.real D) :
    (k * (σ * cross j h l)) * (∫ w in D, marginal d x y Λ k t 0 w) ≤
      (∫ w in D, exactField d x y Λ k t σ j l w) -
        (∫ w in D, exactField d x y Λ k t σ j h w) := by
  classical
  have f (a : ℝ) : IntegrableOn (exactField d x y Λ k t σ j a) D := piece_finite m
  have g : IntegrableOn (marginal d x y Λ k t 0) D :=
    piece_finite (d:=d) (Λ:=Λ) (k:=k) (u:=source x k t 0) (v:=source y k t 0) m
  rw [← integral_const_mul,← integral_sub (f l) (f h)]
  apply integral_mono_ae (g.const_mul _) ((f l).sub (f h))
  filter_upwards with w
  unfold marginal exactField piece
  by_cases i : w ∈ central d Λ k
  · simp only [Pi.sub_apply,ite_eq_left i]
    exact density_lower x pk p q r s z u
  simp only [Pi.sub_apply,ite_eq_right i]
  exact density_lower y pk p q r s z u

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
