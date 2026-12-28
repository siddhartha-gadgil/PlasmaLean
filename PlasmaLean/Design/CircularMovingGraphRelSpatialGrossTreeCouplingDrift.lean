/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingWeights

/-! # Space-time integrability of the measured relativistic generator -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- The singular angular term is integrable against occupied states,
by the phase majorants of the measured equation. -/
theorem generator_int (d : Regular D) (y : SI.System W) (i : Fin 4)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (r s : ℝ) :
    Integrable (fun z : State => generator y i φ ψ z.1 z.2) (occupied D y i r s) := by
  apply (occupied_identity d y i r s _).1.mpr
  have c : Continuous (scalar φ) := f.continuous.smul continuous_const
  have a : Integrable (fun z : State => gainTerm y i φ ψ z.1 z.2) (box D y i r s) :=
    box_major d ((y.u i).forces g) c r s
  have b : Integrable (fun z : State => streamTerm y i φ ψ z.1 z.2) (box D y i r s) :=
    box_major d ((y.u i).flows g) (f.continuous_fderiv (by simp)) r s
  have h : Integrable (fun z : State => reaction y i φ ψ z.1 z.2) (box D y i r s) :=
    box_major d (source_major y i g.continuous) c r s
  exact ((a.add b).sub h).congr (ae_of_all _ fun _ => (generator_split _ _ _ _ _ _).symm)

/-- The time-dependent test generator is integrable, without replacing
the measured Lorentz force or truncating the angular operator. -/
theorem tensor_int (d : Regular D) (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (r s : ℝ) :
    Integrable (tensor y i α φ ψ).2.1 (occupied D y i r s) := by
  have := occupied_finite d y i r s
  have b := occupied_inside d y i r s
  have c := compact d y i r s
  have h : Continuous (fun z : State => deriv α z.1 * pairRead φ ψ z.2) :=
    ((a.continuous_deriv (by simp)).comp continuous_fst).mul
      ((f.continuous.comp (continuous_fst.comp continuous_snd)).mul
        (g.continuous.comp (continuous_snd.comp continuous_snd)))
  have w : Continuous (fun z : State => α z.1) := a.continuous.comp continuous_fst
  obtain ⟨C,k⟩ := c.exists_bound_of_continuousOn w.continuousOn
  exact (compact_int c b h).add ((generator_int d y i f g r s).bdd_mul
    w.aestronglyMeasurable (b.mono k))

/-- Observation of a time-space-momentum tensor at a deterministic slice. -/
theorem sample_integral (p : KineticBalance D y i R) (a : ContDiff ℝ ∞ α)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (k : t ∈ I) :
    (∫ z, (tensor y i α φ ψ).1 z ∂sample D y i t) = α t * reward R i φ ψ t := by
  have m : Measurable (pairRead φ ψ) :=
    (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [sample,integral_map measurable_prodMk_left.aemeasurable
    (tensor_cont y i a f g).aestronglyMeasurable]
  change (∫ z, α t * pairRead φ ψ z ∂phaseStock D y i 1 t) = _
  rw [integral_const_mul,← p.pairs k,
    integral_map (pointPair_meas D i t).aemeasurable m.aestronglyMeasurable]
  rfl

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
