/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxInterior

/-! # Initial jump on a collar, allowing arbitrary bounded interior structure -/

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

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

variable {A U : Set Space} {b d : ℝ}

/-- The observed initial jump only prescribes densities close to the cut.
This permits the plasma's second internal interface inside an outer cut. -/
structure Interface (W D A U : Set Space) : Prop where
  compact : IsCompact (closure A)
  inner : closure A ⊆ D
  op : IsOpen U
  outer : closure D ⊆ U
  inside : U ⊆ W

def Jump (D A U : Set Space) (ρ : ℝ → Space → ℝ) (b d : ℝ) :=
  ∀ᵐ x ∂volume.restrict U, x ∉ A → ρ 0 x = b + D.indicator (fun _ => d) x

theorem Jump.test {l : Space → ℝ} (q : Jump D A U ρ b d)
    (j : MeasurableSet D) (u : MeasurableSet U) (sg : tsupport g ⊆ U) (sl : tsupport l ⊆ U)
    (e : EqOn g l A) (i : Integrable g volume) (k : Integrable l volume)
    (m : Measurable (ρ 0)) (a : ∀ᵐ x ∂volume.restrict U, ‖ρ 0 x‖ ≤ M) :
    testMass g ρ 0 - testMass l ρ 0 =
      ((∫ x, g x) - (∫ x, l x)) * b + ((∫ x in D, g x) - (∫ x in D, l x)) * d := by
  let θ := fun (_ : ℝ) (x : Space) => b + D.indicator (fun _ => d) x
  have z : Step D U θ b d := ae_of_all _ fun _ => rfl
  have y : tsupport (g-l) ⊆ U := (tsupport_sub _ _).trans (union_subset sg sl)
  rw [← integral_sub i k,← integral_sub i.integrableOn k.integrableOn]
  change _ = (∫ x, (g-l) x)*b + (∫ x in D, (g-l) x)*d
  rw [← z.test j u y (i.sub k),local_test sg,local_test sl,local_test y,
    ← integral_sub (i.integrableOn.mul_bdd m.aestronglyMeasurable a)
      (k.integrableOn.mul_bdd m.aestronglyMeasurable a)]
  apply integral_congr_ae
  filter_upwards [q] with x hx
  rw [← sub_mul,Pi.sub_apply]
  by_cases o : x ∈ A
  · rw [e o,sub_self,zero_mul,zero_mul]
  rw [hx o]

theorem Jump.rate (q : Jump D A U ρ b d) (j : MeasurableSet D) (u : MeasurableSet U)
    (f : Frame W T H g v) (s : f.B ⊆ U) (e : EqOn g (shift g T v 0) A)
    (m : Measurable (ρ 0)) (a : ∀ᵐ x ∂volume.restrict U, ‖ρ 0 x‖ ≤ M) :
    translationRate g T v ρ = d * Surface.ballistic D g T v := by
  have y : tsupport g ⊆ f.B := by simpa only [shift_end] using f.inside T ⟨f.ready.1,le_rfl⟩
  have z := f.inside 0 ⟨le_rfl,f.ready.1⟩
  have k : HasCompactSupport (shift g T v 0) :=
    f.compact.of_isClosed_subset (isClosed_tsupport _) z
  rw [translationRate,q.test j u (y.trans s) (z.trans s) e
      (f.smooth.continuous.integrable_of_hasCompactSupport f.bounded)
      ((shift_smooth f.smooth).continuous.integrable_of_hasCompactSupport k) m a,
    Surface.ballistic]
  simp only [shift,sub_zero]
  rw [integral_add_right_eq_self g]
  ring

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
