/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyBirth

/-! # The actual conversion subpopulation and all surviving families -/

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


def Encounter (x : Family) :=
  let t := (markOf x.2).1
  CollisionData x.2 ∧ Flight x.1 ∧ (x.1 first).1 = t ∧ t < (x.1 last).1 ∧
    travel x.1 t = alphaBirth x.2 ∧ Conserves x.2 (x.1 first)

theorem Parents.encounter (s : Parents σ Q) (q : Begun σ F U r Q) (d : Regular D) :
    ∀ᵐ x ∂s.joint, Encounter x := by
  have k := collision σ d
  rw [← s.previous] at k
  filter_upwards [s.joined,(s.fast q).quasiMeasurePreserving.ae (projected_flight q),
    ae_of_ae_map measurable_snd.aemeasurable k] with x h v b
  have e : x.1 first = alphaBirth x.2 := h
  have j : (x.1 first).1 = (markOf x.2).1 := congrArg Prod.fst e
  refine ⟨b.1,v,j,j ▸ v.2.1,?_,e.symm ▸ b.2⟩
  rw [← j]
  exact v.2.2.2.1.trans e

def terminal (x : Family) := x.1 last
def converted := {x | (terminal x).1 < 10}

theorem terminal_meas : Measurable terminal := (measurable_pi_apply _).comp measurable_fst
theorem converted_meas : MeasurableSet converted :=
  measurableSet_lt terminal_meas.fst measurable_const

def Parents.convertedPart (s : Parents σ Q) := s.joint.restrict converted
def Parents.survivors (s : Parents σ Q) := s.joint.restrict convertedᶜ

theorem Parents.split (s : Parents σ Q) : s.convertedPart + s.survivors = s.joint :=
  Measure.restrict_add_restrict_compl converted_meas

theorem Parents.outlet (s : Parents σ Q) (q : Begun σ F U r Q) :
    s.convertedPart.map terminal = slowed D σ.aSystem b w := by
  let V := {z : Book | (z last).1 < 10}
  have m : MeasurableSet V := measurableSet_lt (measurable_pi_apply _).fst measurable_const
  change (s.joint.restrict (Prod.fst ⁻¹' V)).map
    ((fun z : Book => z last) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_fst,← Measure.restrict_map measurable_fst m,
    (s.fast q).map_eq]
  exact q.project_conversion

theorem Parents.persistent (s : Parents σ Q) (q : Begun σ F U r Q) (d : Regular D) :
    ∀ᵐ x ∂s.survivors, Encounter x ∧ (terminal x).1 = 10 := by
  filter_upwards [ae_restrict_of_ae (s.encounter q d),ae_restrict_mem converted_meas.compl]
    with x h b
  exact ⟨h,le_antisymm h.2.1.2.2.1 (not_lt.mp b)⟩

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
