/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionReadings
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteEquations

/-! # The observed thermal equations use the local six-species reaction law -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace ReactionLaw

variable {k : ℝ} (b : Calibrated) (P : Parameters) (u : Cell)

variable {W : Set Space} {s : SI.System W} {v : ℝ → Space → Cell}

theorem agrees {R : ℝ} {i : Fin 6} {g : Phase} {h : Space → ℝ} {m : ℝ}
    (e : Spatial.Matches R i g h) :
    Spatial.Matches R i (fun z => m * g z) (fun p => m * h p) := by
  filter_upwards [e] with p a
  rw [a]
  by_cases hp : p ∈ ball (0 : Space) R <;> simp [hp]

/-- There is one six-population distribution for the source and all
four energy channels. The restrictions for the thermal equations are
almost everywhere equalities in momentum at *every* space-time point. -/
structure Model (k : ℝ) (b : Calibrated) (P : Parameters) (s : SI.System W)
    (v : ℝ → Space → Cell) : Prop where
  equations : Equations k s
  density : ∀ i t x, Spatial.Matches (s.u i).R i.castSucc.castSucc
    (fun z => 10^20 * distribution k v t x z) (pull k k⁻¹ (s.u i).f t x)
  source : ∀ i t x, Spatial.Matches (s.u i).R i.castSucc.castSucc
    (fun z => 10^20 * law k b P (distribution k v t x) z)
    (pull k (k⁻¹^2) (s.u i).S t x)
  powers : readings k b P (distribution k v) = power k (Operation.powers b P v)

theorem model (q : 0 < k) (a : Spatial.Thermal s b P v) : Model k b P s v := by
  refine ⟨equations q s,?_,?_,readings_eq b P q v⟩
  · intro i t x
    have h := agrees (m:=k⁻¹) (a.density i (t/k) (back k x))
    simp only [distribution,population,Operation.restore,mul_left_comm (10^20:ℝ) k⁻¹]
    exact h
  · intro i t x
    have h := agrees (m:=k⁻¹^2) (a.source i (t/k) (back k x))
    simp only [distribution,law_eq _ _ _ q,Operation.restore,mul_left_comm (10^20:ℝ) (k⁻¹^2)]
    exact h

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
