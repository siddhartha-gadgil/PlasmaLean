/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyClock

/-! # Joining tagged alpha histories to their two parents and neutron siblings -/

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


abbrev Family := Book × WithNeutron

def alphaBirth (z : WithNeutron) := read Rel.Kernel.Local.alpha (markOf z)

theorem alphaBirth_meas : Measurable alphaBirth :=
  (read_meas Rel.Kernel.Local.Reaction.outlet_alpha).comp markOf_meas

/-- Antecedents are sampled conditionally on the alpha's inlet,
before looking at the alpha's conversion time. -/
structure Parents (σ : FourTracks D y b P w α) (Q : Measure Run) where
  kernel : Kernel State WithNeutron
  markov : IsMarkovKernel kernel
  previous : (attach (Q.map project) kernel).map Prod.snd = σ.triple
  joined : ∀ᵐ z ∂attach (Q.map project) kernel, origin z.1 = alphaBirth z.2

abbrev Begun (σ : FourTracks D y b P w α) (F : Measure Book)
    (U : Fin 3 → I → Enlarged → ℝ) (r : Arc) (Q : Measure Run) :=
  Complete D σ.aSystem 3 (conversion b w)
    ((reactions D y b P w).map (read Rel.Kernel.Local.alpha)) F U r Q

theorem parents (q : Begun σ F U r Q) : Nonempty (Parents σ Q) := by
  have := q.joined.finite
  have := σ.neutronPaths.finite
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : StandardBorelSpace WithNeutron := inferInstance
  have : Nonempty Book := inferInstance
  have : Nonempty Stochastic.WienerTriple := inferInstance
  have : Nonempty Enlarged := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty Mark := inferInstance
  have : Nonempty Linked := inferInstance
  have : Nonempty WithNeutron := inferInstance
  have m : (Q.map project).map origin = σ.triple.map alphaBirth := by
    change (Q.map project).map (fun z => z first) =
      σ.triple.map (read Rel.Kernel.Local.alpha ∘ markOf)
    rw [q.project_start,← Measure.map_map (read_meas Rel.Kernel.Local.Reaction.outlet_alpha)
      markOf_meas,σ.neutronPaths.events σ.participants]
  obtain ⟨G,g,h,l⟩ := attach_law alphaBirth_meas m
  exact ⟨G,g,h,l⟩

def Parents.joint (s : Parents σ Q) := attach (Q.map project) s.kernel

theorem Parents.fast (s : Parents σ Q) (q : Begun σ F U r Q) :
    MeasurePreserving Prod.fst s.joint (Q.map project) := by
  have := q.joined.finite
  have := s.markov
  exact attached

theorem Parents.marks (s : Parents σ Q) :
    s.joint.map (markOf ∘ Prod.snd) = reactions D y b P w := by
  rw [← Measure.map_map markOf_meas measurable_snd,Parents.joint,s.previous,
    σ.neutronPaths.events σ.participants]

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
