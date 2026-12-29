/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartFlux

/-! # Weak SDE for auxiliary paths with constant candidate clock rate -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


/-- An auxiliary path starts at a true birth or a restart and
has no further removal up to the terminal observation. -/
structure Cohort (D : Set Space) (y : SI.System W) (i : Fin 4) (a : State → ℝ)
    (F : Measure Book) (U : Fin 3 → I → Enlarged → ℝ) : Prop where
  sde : WeakSDE D (system y) i F U
  finite : IsFiniteMeasure (paths F)
  entries : (paths F).map initialPhase = injected D y i a + restarts D y i a
  starts : ∀ᵐ z ∂enlargedLaw F, (initialPhase z).1 ∈ Ioo 0 10
  ends : ∀ᵐ z ∂enlargedLaw F, (exitState z.1).1 = 10

theorem discount_le {x : State} (h : 0 ≤ x.1) : discount x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (le_min h (by norm_num)))

theorem paths_le (h : ∀ᵐ z ∂enlargedLaw F, (initialPhase z).1 ∈ Ioo 0 10) :
    paths F ≤ enlargedLaw F := by
  apply le_trans _ (withDensity_one (μ:=enlargedLaw F)).le
  apply withDensity_mono
  filter_upwards [h] with z k
  exact (ENNReal.ofReal_le_ofReal (discount_le k.1.le)).trans_eq ENNReal.ofReal_one

theorem cohort (d : Regular D) (m : Measurable a) (c : ∀ z, a z ≤ 3)
    (g : ∀ᵐ z ∂box D y i 0 10, 0 ≤ gross y i a z)
    (p : WeakSDE D (system y) i F U) (u : ∀ᵐ x, (y.u i).number 0 x = 0) :
    Cohort D y i a F U := by
  have v : ∀ᵐ x, ((system y).u i).number 0 x = 0 :=
    u.mono fun x h => (empty_initial y x).trans h
  have j : ∀ᵐ z ∂enlargedLaw F, (initialPhase z).1 ∈ Ioo 0 10 := by
    apply ae_of_ae_map (f:=initialPhase) initialPhase_meas.aemeasurable
      (p:=fun z => z.1 ∈ Ioo 0 10)
    rw [show (enlargedLaw F).map initialPhase = created D (system y) i from absent_entry p v]
    exact (clock_interior (y:=system y) (i:=i) d (signed_meas _ _)).mono fun _ h => h.1
  have := p.finite
  exact ⟨p,isFiniteMeasure_of_le _ (paths_le j),
    (paths_entry p u).trans (restart_flux d m c g),j,survives p (immortal d c g)⟩

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
