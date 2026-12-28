/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinMass

/-! # Velocity-Lipschitz tests with Borel spacetime dependence -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

def actual (p : Event × Mark) : Event × Space := (p.1,transportVelocity p.2)

theorem actual_meas : Measurable actual :=
  measurable_fst.prodMk (measurable_transportVelocity.comp measurable_snd)

def measuredVelocities (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  (phaseLaw D (cloud y i h)).map actual

theorem Complete.test (q : Complete h a P)
    {F : Event × Space → ℝ} (m : Measurable F) :
    (∫ p, F p ∂velocities P first last trace) = (∫ z, F z.1 ∂comparison a P) ∧
    (∫ p, F p ∂measuredVelocities D y i h) = (∫ z, F (actual z.2) ∂comparison a P) := by
  constructor
  · rw [← q.left_marginal,Measure.fst,integral_map measurable_fst.aemeasurable
      m.aestronglyMeasurable]
  rw [measuredVelocities,← q.right_marginal,Measure.snd,
    Measure.map_map actual_meas measurable_snd,integral_map
      (actual_meas.comp measurable_snd).aemeasurable m.aestronglyMeasurable]
  rfl

/-- No regularity in the spacetime coordinate is needed, beyond measurability. -/
theorem Paired.lipschitz (q : Paired h a P) (k : 0 < δ)
    {F : Event × Space → ℝ} (m : Measurable F) {B L : ℝ} (u : ∀ p, |F p| ≤ B)
    (l : 0 ≤ L) (b : ∀ z v w, |F (z,v) - F (z,w)| ≤ L*‖w-v‖) :
    |(∫ p, F p ∂velocities P first last trace) - ∫ p, F p ∂measuredVelocities D y i h| ≤
      L * δ * occupancy D y i h := by
  let := q.finite_comparison
  have j (f : Comparison → Event × Space) (s : Measurable f) :
      Integrable (fun z => F (f z)) (comparison a P) :=
    (integrable_const B).mono' (m.comp s).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact u _)
  have j₁ := j _ measurable_fst
  have j₂ := j (fun z => actual z.2) (actual_meas.comp measurable_snd)
  have e : (fun z : Comparison => |F z.1 - F (actual z.2)|) ≤ᵐ[comparison a P]
      (fun z => L*error z) := by
    filter_upwards [q.localized] with z w
    exact (show |F z.1 - F (actual z.2)| ≤ L*error z by
      rw [actual,← w.1]
      exact b _ _ _)
  have c := integral_mono_ae (j₁.sub' j₂).abs (q.error_int.const_mul L) e
  rw [integral_const_mul] at c
  rw [(q.test m).1,(q.test m).2,← integral_sub j₁ j₂,mul_assoc]
  exact abs_integral_le_integral_abs.trans (c.trans (mul_le_mul_of_nonneg_left (q.linear k) l))

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
