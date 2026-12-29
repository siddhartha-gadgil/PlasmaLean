/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyReward

/-! # Testing a future conversion against the common physical past -/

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

def chosen (B : Set Chain) (i j : Duration κ) : Set Family :=
  (Sum.inl ⁻¹' B) ∩ {x | endTime κ x.1 ∈ Ico i.val j.val}

theorem chosen_meas (a : MeasurableSet[filtration p j₁] B₀) (j₂ : Duration κ) :
    MeasurableSet (chosen B₀ j₁ j₂) :=
  ((history WithNeutron p).le _ _ a.1).inter
    (((endTime_meas _).comp measurable_fst) measurableSet_Ico)

/-- A test on the past sees a newly arrived mark only for an endpoint
in the half-open time window. Its event decision is then independent
of the thermal continuation and of the reset momentum. -/
theorem selection (a : MeasurableSet[filtration p j₁] B₀) (e : j₁ ≤ j₂)
    (z : Extended) (φ : Space → ℝ) :
    B₀.indicator (fun u => reward φ j₂ u - reward φ j₁ u) (Sum.inr z) =
      (chosen B₀ j₁ j₂).indicator (fun _ => (1:ℝ)) z.2.1 * φ (after z) := by
  by_cases l : endTime κ z.2.1.1 < j₁.val
  · have v : endTime κ z.2.1.1 < j₂.val := l.trans_le e
    simp [indicator,reward,payment,chosen,l,v,not_le.mpr l]
  have h := not_lt.mp l
  have d := a.2.2 z h
  by_cases r : endTime κ z.2.1.1 < j₂.val
  · by_cases m : Sum.inl z.2.1 ∈ B₀
    · simp [indicator,reward,payment,chosen,l,r,h,m,d.mpr m]
    simp [indicator,chosen,r,h,m,mt d.mp m]
  simp [indicator,reward,payment,chosen,l,r]

theorem reward_increment (q : Begun σ F U r Q) (h : Integrable φ b.ash.law)
    (a : MeasurableSet[filtration p j₁] B₀) (e : j₁ ≤ j₂) :
    (∫ u in B₀, reward φ j₂ u - reward φ j₁ u ∂l.events) =
      s₀.convertedPart.real (chosen B₀ j₁ j₂) * ∫ x, φ x ∂b.ash.law := by
  have := s₀.finite q
  have : IsFiniteMeasure s₀.convertedPart := by unfold Parents.convertedPart; infer_instance
  let g := fun u => reward φ j₂ u - reward φ j₁ u
  have i : Integrable (B₀.indicator g) l.events :=
    ((l.reward_integrable q h j₂).sub (l.reward_integrable q h j₁)).indicator
      ((filtration p).le _ _ a)
  obtain ⟨i₁,i₂⟩ := integrable_add_measure.mp i
  let f := (chosen B₀ j₁ j₂).indicator (fun _ => (1:ℝ))
  have m := chosen_meas a j₂
  have v : Integrable f s₀.convertedPart := (integrable_const _).indicator m
  have z : (fun x : Family => B₀.indicator g (Sum.inl x)) = fun _ => 0 := by
    funext x
    simp [indicator,g,reward]
  change (∫ u in B₀, g u ∂l.events) = _
  rw [← integral_indicator ((filtration p).le _ _ a),events,integral_add_measure i₁ i₂,
    Timeline.left_embed.integral_map,Timeline.right_embed.integral_map,z,integral_zero,zero_add]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => selection a e u φ)) ?_
  refine (Tags.pull_integral l.momentum_law (v.mul_prod h)).trans ?_
  rw [integral_prod_mul]
  simp [f,integral_indicator m]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
