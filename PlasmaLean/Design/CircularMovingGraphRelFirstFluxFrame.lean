/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxTangent

/-! # Two-time control for a spatial test transported at fixed velocity -/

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

structure Frame (W : Set Space) (T H : ℝ) (g : Space → ℝ) (v : Space) where
  B : Set Space
  compact : IsCompact B
  sub : B ⊆ W
  ready : T ∈ Icc 0 H
  smooth : ContDiff ℝ ∞ g
  bounded : HasCompactSupport g
  inside : ∀ r ∈ Icc 0 T, tsupport (shift g T v r) ⊆ B

namespace Frame

variable (f : Frame W T H g v)

def correction (ρ : ℝ → Space → ℝ) (z : ℝ × ℝ) := testMass (tangent g T v z.1) ρ z.2

include f

theorem cont (p : Balance W H M ρ S J) :
    ContinuousOn (correction (g:=g) (T:=T) (v:=v) ρ) (Icc 0 T ×ˢ Icc 0 T) := by
  apply moving_test p f.ready.2 f.compact f.sub (tangent_cont f.smooth)
  · exact fun t h => (tangent_sub f.smooth).trans (f.inside t h)
  exact fun _ _ => tangent_smooth f.smooth

theorem interval (p : Balance W H M ρ S J) (a : s ∈ Icc 0 T) (b : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => testMass (tangent g T v s) ρ u) volume s t ∧
    IntervalIntegrable (fun u => testMass (tangent g T v u) ρ t) volume s t := by
  have y := f.cont p
  have w : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc a b
  exact ⟨(y.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun u => (s,u)) (uIcc s t) (Icc 0 T ×ˢ Icc 0 T) from
      fun _ j => ⟨a,w j⟩)).intervalIntegrable,
    (y.comp (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun u => (u,t)) (uIcc s t) (Icc 0 T ×ˢ Icc 0 T) from
      fun _ j => ⟨w j,b⟩)).intervalIntegrable⟩

theorem change (p : Balance W H M ρ S J) (a : s ∈ Icc 0 T) (b : t ∈ Icc 0 T) :
    testMass (shift g T v t) ρ t - testMass (shift g T v s) ρ t =
      -(∫ u in s..t, testMass (tangent g T v u) ρ t) := by
  have d := p.density t (Icc_subset_Icc_right f.ready.2 b)
  have e (u : ℝ) (j : u ∈ uIcc s t) :
      HasDerivAt (fun y => ∫ x in f.B, shift g T v y x * ρ t x)
        (-testMass (tangent g T v u) ρ t) u := by
    rw [local_test ((tangent_sub f.smooth).trans (f.inside u (uIcc_subset_Icc a b j)))]
    exact tangent_deriv f.smooth f.bounded f.compact d.1
      (ae_restrict_of_ae_restrict_of_subset f.sub d.2) u
  have y := intervalIntegral.integral_eq_sub_of_hasDerivAt e (f.interval p a b).2.neg
  rw [intervalIntegral.integral_neg] at y
  rw [local_test (f.inside t b),local_test (f.inside s a)]
  exact y.symm

end Frame

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
