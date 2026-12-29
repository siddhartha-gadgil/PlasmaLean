/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyPayment

/-! # The mark compensator is the conversion hazard times the thermal momentum law -/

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

variable {φ : Space → ℝ}

theorem reward_sub (p : 0 < κ) (φ : Space → ℝ) (m : ℝ) :
    ∀ᵐ z ∂l.physical κ, ∀ j : Duration κ, reward (fun x => φ x - m) j z =
      reward φ j z - m * (if endTime κ (fast z) < j.val then 1 else 0) := by
  refine Filter.Eventually.filter_mono (l.physical_ae κ) ?_
  rw [events,ae_add_measure_iff]
  refine ⟨Timeline.left_embed.ae_map_iff.mpr ?_,Timeline.right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards [ae_restrict_mem Genealogy.converted_meas.compl] with z h j
    have a : 10 ≤ (z.1 last).1 := not_lt.mp h
    have r : ¬ endTime κ (fast (Sum.inl z)) < j.val :=
      not_lt.mpr (j.property.2.trans (mul_le_mul_of_nonneg_left a p.le))
    rw [ite_eq_right r,mul_zero,sub_zero]
    rfl
  filter_upwards with z j
  by_cases h : endTime κ z.2.1.1 < j.val <;>
    simp [reward,payment,fast,family,h]

/-- Every integrable test of the actual reset momentum is covered,
including indicators of Borel sets. The compensator depends on the
pre-conversion phase and on the fixed ash law. -/
theorem compensation (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ)
    (m : Measurable φ) (h : Integrable φ b.ash.law) :
    ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) (l.physical κ) ∧
      ∀ᵐ z ∂l.physical κ, ∀ j : Duration κ, N j z = reward φ j z -
        (∫ x, φ x ∂b.ash.law) *
          Dilated.exposure κ (Dilated.hazard κ (conversion b w)) (fast z) j.val := by
  have := l.physical_finite q κ
  let v := ∫ x, φ x ∂b.ash.law
  have e : (∫ x, φ x - v ∂b.ash.law) = 0 := by
    rw [integral_sub h (integrable_const v),integral_const,probReal_univ,one_smul]
    exact sub_self v
  have u := l.reward_martingale (φ:=fun x => φ x-v) q p (m.sub measurable_const) (h.sub (integrable_const v)) e
  obtain ⟨Y,y,g⟩ := (l.shared q d p).count
  refine ⟨_,u.add (y.smul v),?_⟩
  filter_upwards [g,l.reward_sub p φ v] with z a r j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r j,a j,conversionValue]
  unfold v
  ring

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
