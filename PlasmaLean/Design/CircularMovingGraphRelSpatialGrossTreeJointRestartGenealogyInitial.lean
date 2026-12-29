/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyLiftAsh

/-! # Thermal test processes wait until entry at the fast terminal time -/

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

/-- A particle has its entry state at all earlier observations. Its
generator integral over the absent segment is empty. -/
theorem initial_value {z : Book} (v : ∀ t ∈ Icc (0:ℝ) (z first).1, travel z t = z first)
    (u : Transition.Jet State) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (z first).1) :
    compensatedAt u t z = u.1 (z first) := by
  have e : Ioc 0 t ∩ lived z = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ b => b.2.1.not_ge (b.1.2.trans ht.2)
  rw [compensatedAt,v t ht,along,e,setIntegral_empty,sub_zero]

theorem ash_clock : ∀ᵐ z ∂l.joint,
    0 < (z.1.1 first).1 ∧ (z.1.1 first).1 = (terminal z.2.1).1 ∧ (z.1.1 last).1 = 10 := by
  have h := l.starts.and l.ends
  rw [← l.paths] at h
  filter_upwards [l.contact,ae_of_ae_map measurable_fst.aemeasurable h] with z e a
  have k := congrArg Prod.fst e
  exact ⟨a.1,k,a.2⟩

theorem ash_pull {R : Book → Prop} (h : ∀ᵐ z ∂l.law, R z) :
    ∀ᵐ z ∂l.joint, R z.1.1 := by
  rw [← l.thermal_paths] at h
  exact ae_of_ae_map measurable_fst.fst.aemeasurable h

theorem waiting (m : u₁ ∈ Kinetic.tests y 3) :
    ∀ᵐ z ∂l.joint, Waiting (realCorrected u₁) z ∧
      extend (realCorrected u₁) firstTime z = u₁.1 (entryState z.1.1) := by
  have b := l.thermal.toProcess
  filter_upwards [l.ash_clock,l.ash_pull b.histories,
    l.ash_pull (b.equation _ m).2] with z h v e
  have u := v.2.2.2.1
  have a : extend (realCorrected u₁) firstTime z = u₁.1 (entryState z.1.1) :=
    (e.1 firstTime).trans (initial_value u _ ⟨le_rfl,h.1.le⟩)
  refine ⟨?_,a⟩
  intro j k
  rw [a]
  exact (e.1 j).trans (initial_value u _ ⟨j.property.1,k.trans_eq h.2.1.symm⟩)

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
