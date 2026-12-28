/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingRestricted

/-! # Dominating conditional occupation by the measured input law -/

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
variable {P Q : Measure (State × State)}
variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- Starts and endpoints of the coupling lie inside the prescribed chamber. -/
theorem endpoints (d : Regular D) (l : r ≤ s) :
    ∀ᵐ z ∂P, z.1 ∈ chamber D y i r s ∧ z.2 ∈ chamber D y i r s := by
  have a := incoming_inside d y i l
  have b := outgoing_inside d y i l
  rw [← p.initial] at a
  rw [← p.final] at b
  exact (ae_of_ae_map measurable_fst.aemeasurable a).and
    (ae_of_ae_map measurable_snd.aemeasurable b)

/-- No input subset can be charged more than the full duration times its
mass. This bound is valid even when the input includes births during the slab. -/
theorem duration_bound (d : Regular D) (l : r ≤ s) {U : Set State} (m : MeasurableSet U) :
    Q.real (Prod.fst ⁻¹' U) ≤ (s-r) * (incoming D y i r s).real U := by
  have := p.finite
  have := incoming_finite d y i r s
  have := outgoing_finite d y i r s
  have a := incoming_inside d y i l
  have b := outgoing_inside d y i l
  have c := compact d y i r s
  have i₀ := compact_int c a (u:=Prod.fst) continuous_fst
  have j := compact_int c b (u:=Prod.fst) continuous_fst
  rw [← p.final] at j
  have e : Integrable (fun z : State × State => z.2.1) P :=
    j.comp_measurable measurable_snd
  have h : P.real (Prod.fst ⁻¹' U) = (incoming D y i r s).real U := by
    rw [← p.initial,Measure.real,Measure.real,Measure.map_apply measurable_fst m]
  have g : (∫ z in Prod.fst ⁻¹' U, z.2.1 ∂P) ≤ P.real (Prod.fst ⁻¹' U) * s := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae e.restrict (integrable_const _)
    filter_upwards [ae_restrict_of_ae (endpoints p d l)] with z k
    exact k.2.1.2
  have f : (incoming D y i r s).real U * r ≤ ∫ z in U, z.1 ∂incoming D y i r s := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) i₀.restrict
    filter_upwards [ae_restrict_of_ae a] with z k
    exact k.1.1
  rw [h] at g
  rw [duration p m]
  linarith only [f,g]

/-- The first marginal of the occupation law is dominated by the inputs. -/
theorem input_bound (d : Regular D) (l : r ≤ s) :
    Q.map Prod.fst ≤ ENNReal.ofReal (s-r) • incoming D y i r s := by
  have := p.finite_occ
  have := incoming_finite d y i r s
  rw [Measure.le_iff]
  intro U m
  rw [Measure.map_apply measurable_fst m,smul_apply,smul_eq_mul,
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr l)]
  exact duration_bound p d l m

/-- Both coordinates of the occupation law are carried by the same
physical chamber. -/
theorem visits (d : Regular D) (l : r ≤ s) :
    ∀ᵐ z ∂Q, z.1 ∈ chamber D y i r s ∧ z.2 ∈ chamber D y i r s := by
  have a := (Measure.absolutelyContinuous_of_le_smul (input_bound p d l)).ae_le
    (incoming_inside d y i l)
  have b := occupied_inside d y i r s
  rw [← p.occupation] at b
  exact (ae_of_ae_map measurable_fst.aemeasurable a).and
    (ae_of_ae_map measurable_snd.aemeasurable b)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
