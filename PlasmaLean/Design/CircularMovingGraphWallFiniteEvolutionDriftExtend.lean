/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftBalance
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorExtend

/-! # Joining the translating and fixed velocity collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

def joined (φ : Space → ℝ) (c : Space) (U : ℝ → Space → Space) (t : ℝ) (x : Space) :=
  if φ x ≤ 1/8 then 0 else if 7/8 ≤ φ x then c else U t x

theorem joined_eq (ht : x ∈ band φ (1/8) (7/8)) : joined φ c U t x = U t x := by
  simp only [joined,ite_eq_right ht.1.not_ge,ite_eq_right ht.2.not_ge]

namespace Layer

variable (h : Layer φ c I B μ p ρ γ N U G) (ht : t ∈ I)
include h ht

theorem zero (hx : φ x < 1/4) : joined φ c U t x = 0 := by
  by_cases a : φ x ≤ 1/8
  · exact ite_eq_left a
  rw [joined_eq (show x ∈ band φ (1/8) (7/8) from ⟨lt_of_not_ge a,by linarith⟩)]
  exact h.low t ht x ⟨lt_of_not_ge a,hx⟩

theorem translate (hx : 3/4 < φ x) : joined φ c U t x = c := by
  by_cases a : 7/8 ≤ φ x
  · simp only [joined,ite_eq_right (show ¬φ x ≤ 1/8 by linarith),ite_eq_left a]
  rw [joined_eq (show x ∈ band φ (1/8) (7/8) from ⟨by linarith,lt_of_not_ge a⟩)]
  exact h.high t ht x ⟨hx,lt_of_not_ge a⟩

omit ht in
theorem regular (d : Continuous φ) (hI : I ∈ 𝓝 t) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry (joined φ c U)) (t,x) := by
  have e : Continuous (fun z : ℝ × Space => φ z.2) := d.comp continuous_snd
  have u : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), z.1 ∈ I := continuousAt_fst hI
  by_cases a : φ x < 1/4
  · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [u,e.continuousAt.eventually (gt_mem_nhds a)] with z hz hy
    exact h.zero hz hy
  by_cases b : 3/4 < φ x
  · apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [u,e.continuousAt.eventually (lt_mem_nhds b)] with z hz hy
    exact h.translate hz hy
  have m : φ x ∈ Ioo (1/8) (7/8) := ⟨by linarith,by linarith⟩
  apply (h.smooth t (mem_of_mem_nhds hI) _ m).congr_of_eventuallyEq
  filter_upwards [e.continuousAt.eventually (isOpen_Ioo.mem_nhds m)] with z hz
  exact joined_eq hz

end Layer

/-- The joined velocity is ambient C², has compact spatial support
independent of time and needs no data at either physical boundary. -/
theorem Layer.local_velocity (h : Layer φ c (Icc (-T) T) B μ p ρ γ N U G)
    (d : Cut φ D E) (o : 0 < T) :
    LocalVelocity univ (tsupport φ) (Icc 0 (T/2)) (joined φ c U) := by
  refine ⟨isOpen_univ,d.compact.isCompact,subset_univ _,?_,?_⟩
  · intro t ht x _
    exact h.regular d.smooth.continuous (Icc_mem_nhds (by linarith [ht.1])
      (by linarith [ht.2])) x
  intro t _ x _ hx
  exact ite_eq_left (by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num)

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
