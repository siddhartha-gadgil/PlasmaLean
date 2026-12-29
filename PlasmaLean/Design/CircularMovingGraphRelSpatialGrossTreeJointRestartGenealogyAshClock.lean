/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshSample

/-! # The strict thermal presence rule agrees with every observed snapshot -/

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

variable {Y₁ : I → Book → ℝ}

/-- At any prescribed time strictly before the final instant, a genuine
conversion at exactly that time is a null event. -/
theorem fast_no_atom (q : Begun σ F U r Q) (b : t < 10) :
    ∀ᵐ z ∂s₀.joint, (terminal z).1 ≠ t := by
  have h : ∀ᵐ z ∂Q.map project, (z last).1 ≠ t := by
    rw [ae_map_iff (p:=fun z : Book => (z last).1 ≠ t) project_meas.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const).compl]
    filter_upwards [q.dynamics,q.no_atom b] with z d e
    rw [d.project_last]
    exact e
  exact (s₀.fast q).quasiMeasurePreserving.ae h

theorem ash_no_atom (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ) (t : ℝ) :
    ∀ᵐ z ∂l.joint, endTime κ z.2.1.1 ≠ t := by
  rcases lt_or_ge (t/κ) 10 with h|h
  · filter_upwards [l.inherited (fast_no_atom (s₀:=s₀) q h)] with z b
    exact fun e => b ((eq_div_iff p.ne').mpr ((mul_comm _ κ).trans e))
  filter_upwards [l.activation q d] with z b
  exact ((mul_lt_mul_of_pos_left b.2.2.1 p).trans_le ((le_div_iff₀' p).mp h)).ne

def present (κ t : ℝ) := fast ⁻¹' leftBefore κ t

theorem ash_present (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ) (ht : t ∈ Duration κ) :
    present κ t =ᵐ[l.physical κ] (ash ⁻¹' living κ t) ∩ finished κ := by
  refine Filter.Eventually.filter_mono (l.physical_ae κ) ?_
  rw [events,ae_add_measure_iff]
  refine ⟨Timeline.left_embed.ae_map_iff.mpr ?_,Timeline.right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards [s₀.persistent q d] with z h
    have v : endTime κ z.1 = κ*10 := congrArg (κ * ·) h.2
    change endTime κ z.1 < t ↔ _ ∧ endTime κ z.1 < κ*10
    simp [v,not_lt.mpr ht.2]
  filter_upwards [l.ash_clock,l.ash_no_atom q d p t] with z h n
  have v : endTime κ z.1.1 = κ*10 := congrArg (κ * ·) h.2.2
  have e : Dilated.launch κ z.1.1 = endTime κ z.2.1.1 := congrArg (κ * ·) h.2.1
  change endTime κ z.2.1.1 < t ↔
    (Dilated.launch κ z.1.1 ≤ t ∧ t ≤ endTime κ z.1.1) ∧ endTime κ z.2.1.1 < κ*10
  rw [e,v]
  exact ⟨fun a => ⟨⟨a.le,ht.2⟩,a.trans_le ht.2⟩,fun a => a.1.1.lt_of_ne n⟩

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
