/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSign
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitMotion

/-! # Every nontrivial radial interval encounters a forbidden scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


theorem ascent {f : ℝ → ℝ} (h : ∀ s ∈ [[0,t]], DifferentiableAt ℝ f s)
    (n : t ≠ 0) (e : f 0 < f t) :
    ∃ s ∈ uIoo 0 t, 0 < s * deriv f s := by
  rcases lt_or_gt_of_ne n with b|b
  · rw [uIoo_of_gt b]
    rw [uIcc_of_ge b.le] at h
    obtain ⟨y,j,d⟩ := exists_deriv_eq_slope f b
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    exact ⟨y,j,mul_pos_of_neg_of_neg j.2 (d.trans_lt
      (div_neg_of_neg_of_pos (sub_neg.mpr e) (sub_pos.mpr b)))⟩
  rw [uIoo_of_lt b]
  rw [uIcc_of_le b.le] at h
  obtain ⟨y,j,d⟩ := exists_deriv_eq_slope f b
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  exact ⟨y,j,mul_pos j.1 ((div_pos (sub_pos.mpr e) (sub_pos.mpr b)).trans_eq d.symm)⟩

include u

theorem forbidden_near (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → ∃ s ∈ uIoo 0 t, ¬Admits v H W μ p q s := by
  obtain ⟨R,V,δ,N,a⟩ := ray v.dom.co u.wall.op u.gap
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr a.positive) a.positive,
    lower u a pm pq] with t ht e n
  have d : [[0,t]] ⊆ Ioo (-δ) δ := ordConnected_Ioo.uIcc_subset
    ⟨neg_lt_zero.mpr a.positive,a.positive⟩ ht
  have z := mul_pos (mul_pos (volume_pos u) (mul_pos pm (sub_pos.mpr pq))) (sq_pos_of_ne_zero n)
  obtain ⟨s,j,k⟩ := ascent (fun _ hx => differentiable u a (d hx)) n (sub_pos.mp (z.trans_le e))
  exact ⟨s,j,fun c => k.not_ge (Admits.sign u pm.le p₀ a (d (uIoo_subset_uIcc_self j)) c)⟩

theorem forbidden (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q) (t : ℝ) (n : t ≠ 0) :
    ∃ s ∈ uIoo 0 t, ¬Admits v H W μ p q s := by
  obtain ⟨d,h,e⟩ := small_interval (forbidden_near u pm pq p₀)
  rcases lt_or_gt_of_ne n with l|l
  · let x := max t (-d)
    have k : x < 0 := max_lt l (neg_lt_zero.mpr h)
    obtain ⟨s,j,g⟩ := e x ⟨le_max_right _ _,k.le.trans h.le⟩ k.ne
    rw [uIoo_of_gt k] at j
    rw [uIoo_of_gt l]
    exact ⟨s,⟨(le_max_left _ _).trans_lt j.1,j.2⟩,g⟩
  let x := min t d
  have k : 0 < x := lt_min l h
  obtain ⟨s,j,g⟩ := e x ⟨(neg_lt_zero.mpr h).le.trans k.le,min_le_right _ _⟩ k.ne'
  rw [uIoo_of_lt k] at j
  rw [uIoo_of_lt l]
  exact ⟨s,⟨j.1,j.2.trans_le (min_le_left _ _)⟩,g⟩

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
