/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyOutlet

/-! # Disintegrating the thermal trajectory at the genuine conversion state -/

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

abbrev Redrawn := Family × Space
abbrev Extended := Enlarged × Redrawn

def reset : Redrawn → State := redraw ∘ Prod.map terminal id
theorem reset_meas : Measurable reset :=
  redraw_meas.comp (terminal_meas.prodMap measurable_id)

/-- The full parent and fast histories, paired with independent thermal
momentum, are attached through the actual thermal entry phase. A
survivor stays separate, without an artificial thermal creation. -/
structure Descendants (s : Parents σ Q) where
  law : Measure Book
  driver : Fin 3 → I → Enlarged → ℝ
  thermal : WeakSDE D y 3 law driver
  starts : ∀ᵐ z ∂enlargedLaw law, 0 < (initialPhase z).1
  ends : ∀ᵐ z ∂enlargedLaw law, (exitState z.1).1 = 10
  kernel : Kernel State Redrawn
  markov : IsMarkovKernel kernel
  prior : (tagged law kernel).map Prod.snd = s.convertedPart.prod b.ash.law
  contact : ∀ᵐ z ∂tagged law kernel, initialPhase z.1 = reset z.2

theorem Parents.finite (s : Parents σ Q) (q : Begun σ F U r Q) : IsFiniteMeasure s.joint :=
  let _ := q.joined.finite
  let _ := s.markov
  Genealogy.finite (Q.map project) s.kernel

theorem Parents.descendants (s : Parents σ Q) (q : Begun σ F U r Q)
    {A : Measure Book} {V : Fin 3 → I → Enlarged → ℝ}
    (d : Regular D) (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (v : ∀ᵐ x, (y.u 3).number 0 x = 0) (p : WeakSDE D y 3 A V) :
    Nonempty (Descendants s) := by
  have := p.finite
  have := s.finite q
  have : IsFiniteMeasure s.convertedPart := by unfold convertedPart; infer_instance
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : StandardBorelSpace WithNeutron := inferInstance
  have : StandardBorelSpace Family := inferInstance
  have : StandardBorelSpace Redrawn := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty WithNeutron := inferInstance
  have : Nonempty Redrawn := inferInstance
  have e : (enlargedLaw A).map initialPhase = created D y 3 := absent_entry p v
  have l : (s.convertedPart.prod b.ash.law).map reset = created D y 3 :=
    redraw_history g h σ.chargedEq terminal_meas (s.outlet q)
  obtain ⟨K,k,m,c⟩ := tag_law reset_meas (e.trans l.symm)
  have j := after_start d y 3
  rw [← e] at j
  exact ⟨A,V,p,ae_of_ae_map initialPhase_meas.aemeasurable j,survives p (no_ash_sink g h D),
    K,k,m,c⟩

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
