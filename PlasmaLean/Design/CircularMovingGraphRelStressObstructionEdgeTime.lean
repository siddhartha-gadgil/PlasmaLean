/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeFlux

/-! # An explicit time window from the flux rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction


/-- From any point inside a closed interval one can fit a one-sided
subinterval of length at most half the original. -/
theorem one_side {a b t h : ℝ} (ht : t ∈ Icc a b) (ph : 0 < h)
    (l : h ≤ (b-a)/2) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ v-u = h ∧ ∀ s ∈ Ioo u v, |s-t| ≤ h := by
  obtain ⟨x,y⟩ := ht
  by_cases q : t+h ≤ b
  · refine ⟨t,t+h,x,by linarith,q,by ring,?_⟩
    rintro s ⟨j,k⟩
    rw [abs_le]
    constructor <;> linarith
  refine ⟨t-h,t,by linarith,by linarith,y,by ring,?_⟩
  rintro s ⟨j,k⟩
  rw [abs_le]
  constructor <;> linarith

/-- If the mean virial falls short by three units of G, then on an
explicit interval it falls short by two units. Here G is the probe mass
on the occupied region and C is the Lipschitz constant of the reading. -/
theorem rate_window {F : ℝ → ℝ} {a b C G l : ℝ}
    (ab : a < b) (p : 0 < G) (pc : 0 ≤ C)
    (i : IntervalIntegrable F volume a b)
    (h : (∫ t in a..b, F t) ≤ (b-a) * ((l-3)*G))
    (rate : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖F s - F t‖ ≤ C * |s-t|) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ v-u = min ((b-a)/2) (G/(2*(C+1))) ∧
      ∀ s ∈ Ioo u v, F s < (l-2)*G := by
  have q := sub_pos.mpr ab
  have j : ∃ t ∈ Icc a b, F t < (l-5/2)*G := by
    by_contra! n
    have y : (∫ _ in a..b, (l-5/2)*G) ≤ ∫ t in a..b, F t :=
      intervalIntegral.integral_mono_on ab.le intervalIntegrable_const i n
    rw [intervalIntegral.integral_const,smul_eq_mul] at y
    linarith only [y,h,mul_pos q p]
  obtain ⟨t,ht,e⟩ := j
  obtain ⟨u,v,x,y,z,l',f⟩ := one_side ht
    (show 0 < min ((b-a)/2) (G/(2*(C+1))) by positivity) (min_le_left _ _)
  refine ⟨u,v,x,y,z,l',?_⟩
  intro s hs
  have g := rate t ht s ⟨x.trans hs.1.le,hs.2.le.trans z⟩
  have a := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp ((f s hs).trans (min_le_right _ _))
  rw [Real.norm_eq_abs] at g
  linarith only [a,e,(abs_le.mp g).2,abs_nonneg (s-t)]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
