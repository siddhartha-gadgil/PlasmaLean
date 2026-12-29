/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSmoothing

/-! # Localizing spatial current tests without a scale-dependent derivative -/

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
namespace Relaxation

/-- Only the first derivative of a probe enters the estimate. -/
structure Probe (a : Space → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  value : ∀ x, ‖a x‖ ≤ B
  slope : ∀ x, ‖fderiv ℝ a x‖ ≤ B

variable {a g : Space → ℝ} {B K : ℝ}

theorem Probe.cut (h : Probe a B) (pb : 0 ≤ B) (c : ContDiff ℝ ∞ g)
    (m : ∀ x, g x ∈ Icc (0:ℝ) 1) (k : ∀ x, ‖fderiv ℝ g x‖ ≤ K) :
    Probe (fun x => g x * a x) (B + B*K) := by
  have pk : 0 ≤ K := (norm_nonneg _).trans (k 0)
  have u (x) : ‖g x‖ ≤ 1 := by rw [Real.norm_of_nonneg (m x).1]; exact (m x).2
  refine ⟨c.mul h.smooth,?_,?_⟩
  · intro x
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (u _)).trans (h.value _)).trans
      (le_add_of_nonneg_right (by positivity))
  intro x
  rw [fderiv_fun_mul (c.differentiable (by simp) x) (h.smooth.differentiable (by simp) x)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (u _)).trans (h.slope _)
  rw [norm_smul]
  exact mul_le_mul (h.value _) (k _) (norm_nonneg _) pb

variable {τ b Λ : ℝ} (d : Device τ b)

/-- The support and its derivative lie within the energy collar.
Equality on the current collar loses no part of the signed reading. -/
theorem localize (pb : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ {Λ}, 0 < Λ → ∀ {a}, Probe a B →
      ∃ q : Space → ℝ, Probe q C ∧ HasCompactSupport q ∧
      EqOn q a (collar d.v Λ 13) ∧ tsupport q ⊆ collar d.v Λ 23 := by
  obtain ⟨K,p,h⟩ := smoothing
  refine ⟨B+B*K,by positivity,?_⟩
  intro Λ pl a ha
  obtain ⟨g,c,m,k,v,z⟩ := h _ (collar_compact d.v pl 17)
  have sub : cthickening 1 (collar d.v Λ 17) ⊆ collar d.v Λ 23 :=
    (cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 17) _).trans (cthickening_mono (by norm_num) _)
  have l : tsupport (fun x => g x * a x) ⊆ collar d.v Λ 23 := by
    refine closure_minimal ?_ (collar_compact d.v pl 23).isClosed
    intro x hx
    by_contra e
    exact hx (by dsimp only; rw [z _ (mt (fun y => sub y) e),zero_mul])
  refine ⟨_,ha.cut pb c m k,(collar_compact d.v pl 23).of_isClosed_subset
    (isClosed_tsupport _) l,?_,l⟩
  intro x hx
  have e : ball x 1 ⊆ collar d.v Λ 17 := by
    intro y hy
    have a := mem_cthickening_of_dist_le y x 1 _ hx (mem_ball.mp hy).le
    exact cthickening_mono (by norm_num : (1:ℝ)+13 ≤ 17) _
      (cthickening_cthickening_subset (by norm_num) (by norm_num) _ a)
  exact (congrArg (fun r => r * a x) (v _ e)).trans (one_mul _)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
