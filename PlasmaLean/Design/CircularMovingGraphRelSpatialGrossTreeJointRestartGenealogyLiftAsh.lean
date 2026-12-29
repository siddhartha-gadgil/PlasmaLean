/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyActivate

/-! # The thermal martingale in the common event filtration -/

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

def Waiting (Y : I → Book → ℝ) (z : Extended) :=
  ∀ j : I, j.val ≤ (terminal z.2.1).1 → extend Y j z = extend Y firstTime z

theorem activated_eq (p : 0 < κ) (z : Extended) (b : Waiting Y₁ z) (j : Duration κ) :
    activated p Y₁ j z = extend Y₁ (instantAt p j) z - extend Y₁ firstTime z := by
  unfold activated
  split
  · rfl
  next e =>
    have u : (instantAt p j).val ≤ (terminal z.2.1).1 := (div_le_iff₀' p).mpr (not_lt.mp e)
    rw [b _ u,sub_self]

theorem activate (q : Begun σ F U r Q) (p : 0 < κ) (h : Martingale Y₁ available l.law)
    (b : ∀ᵐ z ∂l.joint, Waiting Y₁ z) :
    Martingale (fun j => onAsh (activated p Y₁ j)) (filtration p) (l.physical κ) := by
  have := l.events_finite q
  have := l.finite
  have z := l.extend_martingale h
  have v (j : Duration κ) : activated p Y₁ j =ᵐ[l.joint]
      fun x => extend Y₁ (instantAt p j) x - extend Y₁ firstTime x :=
    b.mono fun x e => activated_eq p x e j
  have i (j : Duration κ) : Integrable (activated p Y₁ j) l.joint :=
    ((z.integrable _).sub (z.integrable firstTime)).congr (v j).symm
  have m : Martingale (fun j => onAsh (activated p Y₁ j)) (filtration p) l.events := by
    have a := l.activated_adapted p h
    have d (j) := l.ash_test_integrable (i j)
    refine ⟨a,?_⟩
    intro j k e
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq ((filtration p).le j) (d k)
      (fun _ _ _ => (d j).integrableOn) ?_ (a j).aestronglyMeasurable
    intro B hB _
    have s := (filtration p).le _ _ hB
    rw [l.ash_test (i j) s,l.ash_test (i k) s,
      integral_congr_ae (ae_restrict_of_ae (v j)),integral_congr_ae (ae_restrict_of_ae (v k)),
      integral_sub (z.integrable _).integrableOn (z.integrable _).integrableOn,
      integral_sub (z.integrable _).integrableOn (z.integrable _).integrableOn,
      z.setIntegral_eq (instant_mono p e) hB.2.1]
  exact m.smul_measure (κ^2).toNNReal

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
