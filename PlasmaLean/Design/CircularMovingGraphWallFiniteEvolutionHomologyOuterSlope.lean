/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMotion

/-! # Radial motion forces a slope incompatible with a nontrivial departure -/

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

variable (pm : 0 < μ) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I)
    {f : ℝ → ℝ} (d : ContDiff ℝ 2 f) (p₁ : f 0 = 0)
    (h : ∀ t ∈ I, Radial (core v.R v.z) (core v.S v.w) m t (1 + f t))
include u pm p₀ w d p₁ h


theorem segment_sign (a : Wide (core v.S v.w) W R V δ N)
    (j : ∀ s ∈ Icc (0:ℝ) 1, s*t ∈ I ∧ |f (s*t)| < window δ) :
    f t * deriv (reduced v H W μ p q R) (f t) ≤ 0 := by
  have l := j 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_mul] at l
  have r := in_range l.2
  have e := track a w d p₁ h j
  obtain ⟨Y,b,g⟩ := w.equations t l.1
  have k := Track.static u e (a.charts _ r) (w.motion.chart _ l.1) b
  rw [(region_rate u a.toRay r w.motion l.1 g e.outer.symm (h t l.1) k).deriv]
  exact slope_sign pm.le p₀ (a.scale _ r) (zero_le_one.trans w.adiabatic.le) _

theorem initial_segment (pq : q < p) :
    ∃ η > (0:ℝ), ∀ t : ℝ,
      (∀ s ∈ Icc (0:ℝ) 1, s*t ∈ I ∧ |f (s*t)| < η) → f t = 0 := by
  obtain ⟨R,V,δ,N,a⟩ := wide v.dom.co u.wall.op u.gap
  obtain ⟨c,j,k⟩ := small_interval (lower u a.toRay pm pq)
  refine ⟨min c (window δ),lt_min j (window_pos a.positive),?_⟩
  intro t l
  by_contra n
  have v₀ := l 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_mul,lt_min_iff] at v₀
  have z := mul_pos (mul_pos (volume_pos u) (mul_pos pm (sub_pos.mpr pq))) (sq_pos_of_ne_zero n)
  have sub : [[0,f t]] ⊆ Ioo (-δ) δ :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr a.positive,a.positive⟩ (in_range v₀.2.2)
  obtain ⟨s,b,g⟩ := ascent (fun _ hx => differentiable u a.toRay (sub hx)) n
    (sub_pos.mp (z.trans_le (k _ (abs_le.mp v₀.2.1.le))))
  let F := fun x : ℝ => f (x*t)
  have y : Continuous F := d.continuous.comp (continuous_id.mul continuous_const)
  have e := intermediate_value_uIcc (a := (0:ℝ)) (b := (1:ℝ)) y.continuousOn
  rw [show F 0 = 0 by simp [F,p₁],show F 1 = f t by simp [F],uIcc_of_le zero_le_one] at e
  obtain ⟨r,hr,i⟩ := e (uIoo_subset_uIcc_self b)
  rw [← i] at g
  apply g.not_ge
  apply segment_sign u pm p₀ w d p₁ h a (t := r*t)
  intro y hy
  rw [← mul_assoc]
  have m := l (y*r) ⟨mul_nonneg hy.1 hr.1,(mul_le_of_le_one_left hr.1 hy.2).trans hr.2⟩
  exact ⟨m.1,(lt_min_iff.mp m.2).2⟩

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
