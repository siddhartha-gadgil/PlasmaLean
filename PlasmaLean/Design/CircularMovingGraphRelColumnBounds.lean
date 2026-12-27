/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWave
public import PlasmaLean.Design.CircularMovingGraphRelCapLocal

/-! # Bounds on the regularized axial current independent of the kernel radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {k : MaxwellGroup.Kernel} {h W A : ℝ}

/-- All four spatial averages have unit mass. -/
theorem observe_source_bound (p : k.UnitAt h) {J : Current} (z : 0 ≤ A)
    (d : ∀ᵐ x, ‖J x‖ ≤ A) (x : Space) : ‖k.observe (k.source J) x‖ ≤ A :=
  average_bound p (CapLocal.source_cap k p.l1.le z d) x

theorem projected_bound (p : k.UnitAt h) {J : Current} (z : 0 ≤ A)
    (d : ∀ᵐ x, ‖J x‖ ≤ A) : ∀ᵐ x, ‖project k axis W J x‖ ≤ A := by
  filter_upwards [project_ae k axis W J] with x e
  rw [e]
  by_cases h : x ∈ closedBall (0:Space) W
  · rw [indicator_of_mem h]
    exact observe_source_bound p z d _
  rw [indicator_of_notMem h,norm_zero]
  exact z

def vanishes {Y : Type} [Zero Y] (J : Space → Y) (A : ℝ) : Prop :=
  ∀ᵐ x, A < |⟪x,axis⟫| → J x = 0

theorem farther {x y : Space} (d : A+h < |⟪x,axis⟫|) (l : ‖x-y‖ < h) :
    A < |⟪y,axis⟫| := by
  have c := abs_real_inner_le_norm (x-y) axis
  rw [axis_norm,mul_one,inner_sub_left] at c
  linarith [abs_sub_abs_le_abs_sub ⟪x,axis⟫ ⟪y,axis⟫]

theorem vanishes.average {g : Space → MaxwellGroup.Fiber} (d : vanishes g A)
    (p : k.UnitAt h) {x : Space} (l : A+h < |⟪x,axis⟫|) :
    (∫ y, k.f (x-y) • g y) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [d] with y e
  rcases lt_or_ge ‖x-y‖ h with v | v
  · rw [e (farther l v),smul_zero]; rfl
  rw [p.radius _ v,zero_smul]; rfl

theorem vanishes.double {J : Current} (d : vanishes J A)
    (p : k.UnitAt h) {x : Space} (l : A+h+h < |⟪x,axis⟫|) :
    k.observe (k.source J) x = 0 := by
  have e : vanishes (k.source J) (A+h) := by
    filter_upwards [k.source_ae J] with y r hy
    rw [r]
    exact d.average p hy
  exact e.average p l

theorem vanishes.project {J : Current} (d : vanishes J A) (p : k.UnitAt h) :
    vanishes (Column.project k axis W J) (A+h+h) := by
  filter_upwards [project_ae k axis W J] with x e o
  rw [e]
  by_cases j : x ∈ closedBall (0:Space) W
  · rw [indicator_of_mem j]
    apply d.double p
    simpa only [foot,real_inner_smul_left,real_inner_self_eq_norm_sq,
      axis_norm,one_pow,mul_one] using o
  rw [indicator_of_notMem j]
variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R b : ℝ}
    {F : ℝ → Total → Total} {p : 0 ≤ T}
    {D : Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Model m q pm k p D axis W ρ M N P R F x₀ u₀ u f)

theorem Model.signal_off (hk : k.UnitAt h) {s y : ℝ}
    (o : vanishes (current m q pm (f s)) A) (l : A+h+h+h+h < |y|) :
    r.signal (s,y) = 0 := by
  rw [r.signal_eq,(o.project hk).double hk,map_zero]
  simpa only [real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm,one_pow,mul_one] using l

def signalBound (q : Fin 6 → ℝ) (A L : ℝ) := ‖readE‖ * CapLocal.ceiling q A L

theorem Model.signal_bound (hk : k.UnitAt h) {s L : ℝ}
    (z : 0 ≤ A) (box : Box A (f s))
    (cap : ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f s y = 0) (y : ℝ) :
    ‖r.signal (s,y)‖ ≤ signalBound q A L := by
  rw [signal_eq]
  refine (readE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (observe_source_bound hk (CapLocal.ceiling_pos q z L)
      (projected_bound hk (CapLocal.ceiling_pos q z L) ?_) _) (norm_nonneg _))
  exact (CapLocal.bounded_moments m q pm box cap).mono fun _ e => e.2

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
