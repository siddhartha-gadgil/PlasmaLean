/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageShort
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceSteps

/-! # Following one side along a history missing the level -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

structure Stairs (ψ : ℕ → ℝ → ℝ) (κ : ℕ → ℝ) (M : ℝ) : Prop where
  regular : ∀ n, ContDiff ℝ ∞ (ψ n)
  positive : ∀ n, 0 < κ n
  limit : Tendsto κ atTop (𝓝 0)
  slope : ∀ n t, 0 ≤ deriv (ψ n) t
  left : ∀ n t, t ≤ -κ n → ψ n t = 0
  right : ∀ n t, κ n ≤ t → ψ n t = 1
  covers : ∀ n t, ψ n t ∈ Icc (0:ℝ) 1
  steep : ∀ n t, κ n * deriv (ψ n) t ≤ M

theorem stairs : ∃ ψ κ M, Stairs ψ κ M := by
  obtain ⟨M,_,f⟩ := smooth_steps
  let κ := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have p (n : ℕ) : 0 < κ n := by unfold κ; positivity
  choose ψ m l b c d e using fun n => f (κ n) (p n)
  exact ⟨ψ,κ,M,m,p,tendsto_one_div_add_atTop_nhds_zero_nat,l,b,c,d,e⟩

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ}

def atScale (g : Space → ℝ) (ℓ : ℝ) (x : Space) := g (ℓ⁻¹ • x)

theorem same_side (s : Short ℓ z) (p : Stairs ψ κ M) (a : Continuous h)
    (nz : ∀ t ∈ live z, h (trace ℓ z t) ≠ 0) :
    ∀ᶠ n in atTop, ∀ t ∈ live z,
      ψ n (h (trace ℓ z t)) = label (atScale h ℓ) z := by
  let F := fun t => h (trace ℓ z t)
  have c : ContinuousOn F (live z) := a.comp_continuousOn s.cont
  let r := (z first).1
  have m : r ∈ live z := left_mem_Icc.mpr s.order
  have e : z ∈ side (atScale h ℓ) ↔ 0 < F r := by
    simp only [side,mem_ofPred_eq,atScale,F,r,trace,particlePosition,s.enter]
  obtain ⟨t,w,k⟩ := isCompact_Icc.exists_isMinOn ⟨r,m⟩ c.abs
  filter_upwards [p.limit.eventually (gt_mem_nhds (abs_pos.mpr (nz t w)))] with n b u q
  have d : κ n ≤ |F u| := b.le.trans (k q)
  have no : (0:ℝ) ∉ F '' live z := fun ⟨v,j,l⟩ => nz v j l
  rw [label,if_congr e rfl rfl]
  split
  next v =>
    have j : 0 < F u := lt_of_not_ge fun i =>
      no (isPreconnected_Icc.intermediate_value q m c ⟨i,v.le⟩)
    rw [abs_of_pos j] at d
    exact p.right n _ d
  next v =>
    have j : F u ≤ 0 := le_of_not_ge fun i =>
      no (isPreconnected_Icc.intermediate_value m q c ⟨le_of_not_gt v,i⟩)
    rw [abs_of_nonpos j] at d
    exact p.left n _ (le_neg.mpr d)

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
