/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinSide

/-! # No crossing in the interval forces a constant side -/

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

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}
namespace Bin

theorem same_side (ab : a ≤ b) (s : Held z) (p : Stairs ψ κ M) (a₀ : Continuous h)
    (nz : ∀ t ∈ Icc (a:ℝ) b, h (trace ℓ z t) ≠ 0) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (a:ℝ) b,
      ψ n (h (trace ℓ z t)) = label a (atScale h ℓ) z := by
  let F := fun t => h (trace ℓ z t)
  have c : ContinuousOn F (Icc (a:ℝ) b) :=
    a₀.comp_continuousOn ((s.continuous.snd.fst.const_smul ℓ⁻¹).mono (Icc_subset_Icc a.property.1 b.property.2))
  let r : ℝ := a
  have m : r ∈ Icc (a:ℝ) b := left_mem_Icc.mpr ab
  have e : z ∈ side a (atScale h ℓ) ↔ 0 < F r := by
    rfl
  obtain ⟨t,w,k⟩ := isCompact_Icc.exists_isMinOn ⟨r,m⟩ c.abs
  filter_upwards [p.limit.eventually (gt_mem_nhds (abs_pos.mpr (nz t w)))] with n b₀ u q
  have d : κ n ≤ |F u| := b₀.le.trans (k q)
  have no : (0:ℝ) ∉ F '' Icc (a:ℝ) b := fun ⟨v,j,l⟩ => nz v j l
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


def ExactAt (a : I) (χ h : Space → ℝ) (u : Jet Phase) (z : Book) (x : Phase) :=
  gap a χ h z x = 0 ∨ (u.1 x = 0 ∧ u.2.1 x = 0)

theorem missing (ab : a ≤ b) (w : Held z) (g : Short ℓ z) (p : Stairs ψ κ M)
    (a₀ : Continuous h) (o : Only h A U ℓ) (k : Local u A ℓ)
    (f : (Icc (a:ℝ) b ∩ live z).Nonempty)
    (q : z ∉ Rice.Wait.seen U ℓ Δ s) (l : (a:ℝ) = s-Δ) (j : (b:ℝ) = s+Δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (a:ℝ) b,
      ExactAt a (gateAt (ψ n) h ℓ) (atScale h ℓ) u z (travel z t) := by
  by_cases e : ∃ t ∈ Icc (a:ℝ) b, trace ℓ z t ∈ A
  · obtain ⟨t,m,v⟩ := e
    obtain ⟨t',⟨_,c⟩,h₀⟩ := w.clip f m
    have i : trace ℓ z t' ∈ A := by
      simpa only [trace,particlePosition,h₀] using v
    have nz (r : ℝ) (d : r ∈ Icc (a:ℝ) b) : h (trace ℓ z r) ≠ 0 := by
      intro x
      obtain ⟨r',⟨y,e⟩,h₁⟩ := w.clip f d
      have n := mem_cthickening_of_dist_le _ _ _ A i (g.distance _ e _ c)
      have t : h (trace ℓ z r') = 0 := by simpa only [trace,particlePosition,h₁] using x
      have b : |r'-s| ≤ Δ := abs_le.mpr ⟨by linarith only [l,y.1],by linarith only [j,y.2]⟩
      exact q ⟨r',⟨e,between y⟩,b,o _ n t⟩
    filter_upwards [same_side ab w p a₀ nz] with n u
    exact fun t d => Or.inl (sub_eq_zero.mpr (u t d))
  exact Eventually.of_forall fun _ t d => Or.inr (k _ (fun x => e ⟨t,d,x⟩))

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
