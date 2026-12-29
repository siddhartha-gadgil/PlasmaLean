/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyTransfer

/-! # The two fast processes are constant after the actual endpoint -/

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
set_option synthInstance.maxSize 512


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


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

theorem endpoint (q : Begun σ F U r Q) (p : 0 < κ) :
    ∀ᵐ z ∂s₀.physical κ, ∀ t ∈ Duration κ, endTime κ z.1 ≤ t →
      phaseAt κ z.1 t = outlet κ z.1 := by
  have h : ∀ᵐ z ∂Dilated.law κ Q, ∀ t ∈ Duration κ, endTime κ z ≤ t →
      phaseAt κ z t = outlet κ z := by
    filter_upwards [population_ae κ q.projected] with z v t ht e
    obtain ⟨x,rfl,d⟩ := v
    rw [endTime,d.project_last] at e
    have m : finish x ≤ t/κ := (le_div_iff₀' p).mpr e
    rw [projected_phase d p ht,phase_after m d.toCoherent,outlet,d.project_last]
  exact (s₀.physical_fst q κ).quasiMeasurePreserving.ae h

theorem flat_count {z : Book} (e : j₁ ≤ j₂) (v : endTime κ z < j₁.val) :
    conversionValue κ a z j₁.val = conversionValue κ a z j₂.val := by
  have w : endTime κ z < j₂.val := v.trans_le e
  simp only [conversionValue,Dilated.exposure,v,w,ite_true,min_eq_right v.le,min_eq_right w.le]

theorem flat_kinetic (q : Begun σ F U r Q) (p : 0 < κ) (f g : State → ℝ) :
    ∀ᵐ z ∂s₀.physical κ, ∀ i j : Duration κ, i ≤ j → endTime κ z.1 < i.val →
      kineticValue κ f g z.1 i.val = kineticValue κ f g z.1 j.val := by
  filter_upwards [endpoint (s₀:=s₀) q p] with z h i j e v
  have w : endTime κ z.1 < j.val := v.trans_le e
  simp only [kineticValue,h _ i.property v.le,h _ j.property w.le,Dilated.exposure,
    min_eq_right v.le,min_eq_right w.le]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
