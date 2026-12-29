/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyParents

/-! # Physical conversion and kinetic laws with the full incident and neutron history visible -/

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


open Dilated

def Parents.physical (s : Parents σ Q) (κ : ℝ) :=
  (κ^2).toNNReal • s.joint

theorem Parents.physical_fst (s : Parents σ Q) (q : Begun σ F U r Q) (κ : ℝ) :
    MeasurePreserving Prod.fst (s.physical κ) (Dilated.law κ Q) := by
  refine ⟨measurable_fst,?_⟩
  rw [physical,Measure.map_smul _ measurable_fst.aemeasurable,(s.fast q).map_eq]
  rfl

theorem Parents.physical_triple (s : Parents σ Q) (κ : ℝ) :
    (s.physical κ).map Prod.snd = (κ^2).toNNReal • σ.triple := by
  rw [physical,Measure.map_smul _ measurable_snd.aemeasurable,Parents.joint,s.previous]

theorem Parents.physical_mark (s : Parents σ Q) (κ : ℝ) :
    (s.physical κ).map (markOf ∘ Prod.snd) = (κ^2).toNNReal • reactions D y b P w := by
  rw [physical,Measure.map_smul _ (markOf_meas.comp measurable_snd).aemeasurable,s.marks]

theorem Parents.injection (s : Parents σ Q) (κ : ℝ) :
    ∀ᵐ x ∂s.physical κ, inlet κ x.1 = expand κ (alphaBirth x.2) := by
  have l : ae (s.physical κ) ≤ ae s.joint :=
    (Measure.smul_absolutelyContinuous (c:=((κ^2).toNNReal : ℝ≥0∞))).ae_le
  exact l (s.joined.mono fun _ e => congrArg (expand κ) e)

theorem previous_known (p : 0 < κ) (t : Duration κ) :
    Measurable[history WithNeutron p t] (Prod.snd : Family → WithNeutron) := by
  rw [history,Filtration.comp_apply]
  exact @measurable_snd _ _ (available (instantAt p t)) _

structure Inherited (p : 0 < κ) (E B : ℝ → Space → Space) (ν : ℝ → ℝ)
    (a : State → ℝ) (μ : Measure Family) : Prop where
  count : ∃ N : Duration κ → Family → ℝ, Martingale N (history WithNeutron p) μ ∧
    ∀ᵐ z ∂μ, ∀ u : Duration κ, N u z = conversionValue κ a z.1 u.val
  kinetic : ∀ ξ : ℝ → ℝ, ∀ φ ψ : Space → ℝ, ContDiff ℝ ∞ ξ → ContDiff ℝ ∞ φ →
    ContDiff ℝ ∞ ψ →
    ∃ N : Duration κ → Family → ℝ, Martingale N (history WithNeutron p) μ ∧
      ∀ᵐ z ∂μ, Continuous (fun u => N u z) ∧
        ∀ u : Duration κ, N u z = kineticValue κ (Dilated.observable ξ φ ψ)
          (Dilated.operator 3 E B ν ξ φ ψ) z.1 u.val

theorem Parents.inherit (s : Parents σ Q) (q : Begun σ F U r Q)
    {p : 0 < κ} {E B : ℝ → Space → Space} {ν : ℝ → ℝ}
    (v : Martingales p 3 E B ν a (Dilated.law κ Q)) :
    Inherited p E B ν a (s.physical κ) := by
  have := q.joined.finite
  have := s.markov
  have m := s.physical_fst q κ
  constructor
  · obtain ⟨Y,y,l⟩ := v.count
    exact ⟨_,preserve_physical p y,m.quasiMeasurePreserving.ae l⟩
  intro ξ φ ψ h f b
  obtain ⟨Y,y,l⟩ := v.motion ξ φ ψ h f b
  exact ⟨_,preserve_physical p y,m.quasiMeasurePreserving.ae l⟩

theorem Parents.physical_equations (s : Parents σ Q) (q : Begun σ F U r Q)
    (d : Regular D) (p : 0 < κ) :
    Inherited p (Dilute.field κ y.E) (Dilute.field κ y.B)
      (fun l => (α 4 / l^3)/κ) (conversion b w) (s.physical κ) := by
  have j := Dilated.martingales q d p
  rw [σ.fields.1,σ.fields.2,σ.spin] at j
  exact s.inherit q j

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
