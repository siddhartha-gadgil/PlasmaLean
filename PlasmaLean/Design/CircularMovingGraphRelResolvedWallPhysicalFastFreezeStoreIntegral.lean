/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreWeight

/-! # Cohort response for a finite pulse with a short startup interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Inventory

variable {s B D Z : ℝ} {U V : ℝ → ℝ}

theorem drain_integral (q : Store U V D) (d₀ : 0 ≤ D)
    (l : s ≤ t) (b : 0 ≤ s) (h : t ≤ 10)
    {F : ℝ → ℝ} (i : IntervalIntegrable F volume s t)
    (p : ∀ u ∈ Ioo s t, -(3 * retained t u)*U u + released t u*V u ≤ F u) :
    -(3*D*s*t) ≤ ∫ u in s..t, F u := by
  have a := derivative_bound q d₀ l b h
  have k := intervalIntegral.integral_mono_on_of_le_Ioo l a i p
  have m : ContinuousOn (fun u => released t u * U u) (Icc s t) :=
    (released_cont t).continuousOn.mul (q.cont.mono (Icc_subset_Icc b h))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l m
    (fun u v => (released_change t u).mul (q.change u (Ioo_subset_Ioo b h v))) a] at k
  have j : released t t = 0 := by simp [released,retained]
  rw [j,zero_mul,zero_sub] at k
  refine le_trans (neg_le_neg ?_) k
  have r : released t s ≤ 3*t := by linarith only [(released_bounds l).2,b]
  refine le_trans (mul_le_mul r (q.cap ⟨b,l.trans h⟩)
    (q.nonneg s ⟨b,l.trans h⟩) (by linarith only [l,b])) ?_
  exact le_of_eq (by ring)

def drained (r : Physical d L hi α K) (A : Set Space) (t u : ℝ) :=
  released t u * birth r A u

theorem drained_int (r : Physical d L hi α K) (A : Set Space)
    (t : ℝ) {v₀ : ℝ} (p : v₀ ∈ Icc (0:ℝ) 10) :
    IntervalIntegrable (drained r A t) volume 0 v₀ :=
  (meter_interval r (Operation.produced_meter v.a.p b.box) p A).continuousOn_mul
    (released_cont t).continuousOn

theorem drained_nonneg (r : Physical d L hi α K) (A : Set Space) (p : s ∈ Icc (0:ℝ) t) :
    0 ≤ ∫ u in (0:ℝ)..s, drained r A t u :=
  intervalIntegral.integral_nonneg p.1 fun u h =>
    mul_nonneg (released_bounds (h.2.trans p.2)).1.1 (birth_nonneg r A u)

theorem drained_budget (q : Store U V D) (d₀ : 0 ≤ D) {T J : ℝ}
    (r : Physical d L hi α K) (b₀ : 0 ≤ B) (c₀ : 0 ≤ J) (p : 0 ≤ Z)
    (e : η ∈ Icc (0:ℝ) T)
    (early : ∀ z ∈ Icc (0:ℝ) T, alphaEnergy v.a.p r.cells A z ≤ B*z*z)
    (late : ∀ z ∈ Ioo η 10, |power r A z - V z| ≤ J*η)
    (held : ∀ z ∈ Icc (0:ℝ) 10, alphaRate v.a.p r.cells A z ≤ 3*U z + Z*η)
    (ht : t ∈ Icc (0:ℝ) 10) :
    alphaEnergy v.a.p r.cells A t ≤
      (∫ u in (0:ℝ)..t, drained r A t u) + (B+3*D+J+Z)*η*t := by
  have j := e.1
  have g := ht.1
  rcases le_total t η with y|y
  · have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y b₀) g
    have k : 0 ≤ (3*D+J+Z)*η*t := by positivity
    linarith only [a,k,early t ⟨g,y.trans e.2⟩, drained_nonneg r A (show t ∈ Icc 0 t from ⟨g,le_rfl⟩)]
  have he : η ∈ Icc (0:ℝ) 10 := ⟨j,y.trans ht.2⟩
  have w := drained_int r A t he
  have u := w.symm.trans (drained_int r A t ht)
  have a : IntervalIntegrable (alphaRate v.a.p r.cells A) volume 0 η :=
    meter_interval r (Operation.deposit_meter v.a.p b.box) he A
  have b₁ := a.symm.trans (show IntervalIntegrable (alphaRate v.a.p r.cells A) volume 0 t from
    meter_interval r (Operation.deposit_meter v.a.p b.box) ht A)
  have i := (u.sub b₁).add (intervalIntegrable_const (c:=J*η + Z*η))
  have k := drain_integral q d₀ y j ht.2 i (by
    intro z l
    have m := (abs_le.mp (late z ⟨l.1,l.2.trans_le ht.2⟩)).1
    rw [power_eq] at m
    refine weighted_derivative l.2.le (mul_nonneg c₀ j) (mul_nonneg p j) ?_
      (held z ⟨j.trans l.1.le,l.2.le.trans ht.2⟩)
    linarith only [m])
  rw [intervalIntegral.integral_add (u.sub b₁) intervalIntegrable_const,
    intervalIntegral.integral_sub u b₁,intervalIntegral.integral_const,smul_eq_mul] at k
  have v₀ := drained_nonneg r A ⟨j,y⟩
  have v₁ := mul_le_mul_of_nonneg_left y (mul_nonneg b₀ j)
  have v₂ : 0 ≤ (J+Z)*η^2 := by positivity
  have b₂ := early η e
  unfold alphaEnergy at b₂ ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals w u,
    ← intervalIntegral.integral_add_adjacent_intervals a b₁]
  linarith only [k,v₀,v₁,v₂,b₂]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
