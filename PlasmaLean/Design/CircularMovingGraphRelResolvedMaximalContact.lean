/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalStart

/-! # An SI maximal inequality at arbitrary active times for thermal histories -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

def hit (φ : Gross.Tree.Kinetic.State → ℝ) (r : ℝ) : Set Book :=
  {z | ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, r ≤ φ (travel z t)}

/-- A nonnegative barrier need not be bounded by one. It is charged
at its actual entrance value and by the positive part of its generator
integrated against the actual phase occupation. The incoming measure
includes the initial inventory and births during the pulse. -/
theorem inequality (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) (n : ∀ x ∈ chamber D y i 0 10, 0 ≤ u.1 x) (pr : 0 < r) :
    P.real (hit u.1 r) * r ≤ (∫ s, u.1 s ∂incoming D y i 0 10) +
      ∫ s, max (u.2.1 s) 0 ∂occupied D y i 0 10 := by
  have := p.finite
  obtain ⟨c,m,k⟩ := regularity d a
  have l : Integrable (along (gain u.2.1) 0 10) P :=
    along_int p (gain_meas m) k.pos_part
  have g : ∀ v, Measurable[available v] (reading u v) :=
    fun v => c.measurable.comp (p.adapted v).measurable
  have h : ∀ᵐ z ∂P, Continuous (fun v => reading u v z) :=
    p.histories.mono fun _ j => c.comp (continuousOn_iff_continuous_domRestrict.mp j.1)
  have q : 0 ≤ᵐ[P] reading u stop :=
    p.histories.mono fun z j => n _ (j.2.2.2.2.2.1 _ stop.property)
  have : Nonempty I := ⟨start⟩
  have b := charge (p.equation u a).1 l g h (reading_le d p a) stop
    (fun v => v.property.2) q pr
  rw [end_value d p a,expectation d p m k] at b
  refine le_trans (mul_le_mul_of_nonneg_right (measureReal_mono ?_ (measure_ne_top _ _)) pr.le) b
  rintro z ⟨t,j,v⟩
  exact ⟨⟨t,j.2⟩,v⟩

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
