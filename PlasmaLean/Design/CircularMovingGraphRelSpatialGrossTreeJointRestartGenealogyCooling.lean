/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyContact

/-! # Pathwise cooling at the compensated conversion time -/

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


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


/-- The completed kinetic trajectory loses energy at its conversion
mark. The inequalities concern actual momenta on both sides. -/
def Cooling (z : Extended) :=
  let p := before z.2.1
  let v := after z
  let E := shellK Collision.A
  E p ∈ Ioo 1000 7000 ∧ E v ∈ Icc 0 100 ∧ p ≠ v ∧ E p - E v ∈ Ioo 900 7000

theorem cooling (q : Begun σ F U r Q) (g : Operation.Cells P M L w) :
    ∀ᵐ z ∂l.joint, Cooling z := by
  have a := conversion_band g D σ.aSystem b
  rw [← s₀.outlet q] at a
  have e : ∀ᵐ z ∂s₀.convertedPart, shellK Collision.A (before z) ∈ Ioo 1000 7000 :=
    ae_of_ae_map terminal_meas.aemeasurable a
  have k := Measure.quasiMeasurePreserving_snd (μ:=s₀.convertedPart) |>.ae b.ash.support
  rw [← l.previous] at e
  rw [← l.momentum] at k
  filter_upwards [ae_of_ae_map measurable_snd.fst.aemeasurable e,
    ae_of_ae_map (measurable_snd.fst.prodMk after_meas).aemeasurable k] with z f h
  change shellK Collision.A (before z.2.1) ∈ Ioo 1000 7000 at f
  change shellK Collision.A (after z) ∈ Icc 0 100 at h
  refine ⟨f,h,?_,?_,?_⟩
  · intro t
    rw [t] at f
    linarith [f.1,h.2]
  · linarith [f.1,h.2]
  · linarith [f.2,h.1]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
