/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterateData
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyDiffShift

/-! # Signed explicit steps on one integer time grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {E : Profile ι → ℝ} {f : Profile ι}

namespace March

variable {h C : ℝ} {k l : ℤ}

def update (A : Coeff ι) (h δ : ℝ) (u : Profile ι) :=
  u + δ • rhs A h u

/-- Forward and backward Euler iterates both start at index zero. -/
def states (A : Coeff ι) (f : Profile ι) (h : ℝ) (k : ℤ) : Profile ι :=
  if 0 ≤ k then (update A h (h^2))^[k.toNat] f
  else (update A h (-(h^2)))^[(-k).toNat] f

theorem initial (A : Coeff ι) (f : Profile ι) (h : ℝ) : states A f h 0 = f := by
  simp [states]

theorem positive (hk : 0 ≤ k) :
    states A f h k = (update A h (h^2))^[k.toNat] f := ite_eq_left hk

theorem negative (hk : k ≤ 0) :
    states A f h k = (update A h (-(h^2)))^[(-k).toNat] f := by
  rcases hk.eq_or_lt with rfl|hk
  · simp [initial]
  · exact ite_eq_right (not_le.mpr hk)

theorem forward (hk : 0 ≤ k) :
    states A f h (k+1) = update A h (h^2) (states A f h k) := by
  rw [positive (by omega : 0 ≤ k+1),positive hk,
    show (k+1).toNat = k.toNat+1 by omega,Function.iterate_succ_apply']

theorem backward (hk : k ≤ 0) :
    states A f h (k-1) = update A h (-(h^2)) (states A f h k) := by
  rw [negative (by omega : k-1 ≤ 0),negative hk,
    show (-(k-1)).toNat = (-k).toNat+1 by omega,Function.iterate_succ_apply']

theorem regular_rhs (a : Localized A) {u : Profile ι} (c : ContDiff ℝ ∞ u) (h : ℝ) :
    ContDiff ℝ ∞ (rhs A h u) := by
  rw [contDiff_pi]
  intro i
  unfold rhs
  refine ContDiff.sum fun b _ => ContDiff.sum fun j _ => ?_
  exact ((a.smooth b i j).comp (contDiff_id.prodMk c)).mul
    (smooth_centered (contDiff_pi.mp c j) h b)

theorem compact_rhs (a : Localized A) (u : Profile ι) (h : ℝ) :
    HasCompactSupport (rhs A h u) := by
  obtain ⟨K,k,v⟩ := a.support
  refine HasCompactSupport.of_support_subset_isCompact k ?_
  intro x hx
  by_contra e
  apply hx
  funext i
  simp [rhs,v _ _ _ x e]

theorem regular_update (a : Localized A) {u : Profile ι}
    (c : ContDiff ℝ ∞ u ∧ HasCompactSupport u) (h δ : ℝ) :
    ContDiff ℝ ∞ (update A h δ u) ∧ HasCompactSupport (update A h δ u) :=
  ⟨c.1.add ((regular_rhs a c.1 h).const_smul δ),
    c.2.add ((compact_rhs a u h).comp_left (g := fun y => δ • y) (smul_zero _))⟩

theorem regular (a : Localized A) (c : ContDiff ℝ ∞ f) (b : HasCompactSupport f)
    (h : ℝ) (k : ℤ) :
    ContDiff ℝ ∞ (states A f h k) ∧ HasCompactSupport (states A f h k) := by
  induction k using Int.induction_on with
  | zero => rw [initial]; exact ⟨c,b⟩
  | succ n ih =>
    rw [forward (by omega : 0 ≤ (n:ℤ))]
    exact regular_update a ih _ _
  | pred n ih =>
    rw [backward (by omega : -(n:ℤ) ≤ 0)]
    exact regular_update a ih _ _

end March

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
