/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBand

/-! # A common window of translated solutions for the flat launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

variable {P : Angles → Angles} {α η ζ H M ε s b σ J R d : ℝ}

def wallWindow (α η H : ℝ) := wallFrequencies α η H ×ˢ Icc (0:ℝ) H

theorem wall_window {M ε s : ℝ} (pe : 0 < η) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (hm : 2 ≤ M) (he : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε (min η ζ/2) s ≤ 1/4) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P : Angles → Angles} {H b σ J R d : ℝ},
      WallBand P α η H M ε s b σ J R d → H ≤ R → 2*π*H ≤ d →
      let e := (M+J*R+1)*H+M*(2*π*H)
      wallError M K J*e ≤ σ^42/2^44 → wallMove M K*e ≤ d*σ^22/2 →
      ∃ (X : Plane → ℂ → Angles) (v : Plane → Angles),
        ∀ q ∈ wallWindow α η H,
          WallTrial P (flatLaunch q.2) (X q) (v q) (2*π*q.1) (wallWidth b σ) d 0 ∧
          (q.2 = 0 → -(v q).1.re/(2*π) = α-q.1) := by
  obtain ⟨K,hk,solve⟩ := wall_solve hm (half_pos (lt_min pe pz)) he sm ps us small
  refine ⟨K,hk,?_⟩
  intro P H b σ J R d h hr hd e err mv
  obtain ⟨B,data⟩ := h.seed
  have p := h.p
  have pd := h.pd
  have hp := h.hp
  have pm : 0 < M := by linarith
  have pj := data.pj
  have pr := data.pr
  have all (q : Plane) (m : q ∈ wallWindow α η H) :
      ∃ X v, WallTrial P (flatLaunch q.2) X v (2*π*q.1) (wallWidth b σ) d 0 ∧
        (q.2 = 0 → -v.1.re/(2*π) = α-q.1) := by
    have near : |q.1-α| ≤ H := by
      rcases m.1 with eq|⟨_,l,u⟩
      · simp [eq,hp.le]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have rad : |q.2| ≤ H := by rw [abs_of_nonneg m.2.1]; exact m.2.2
    by_cases z : q.2 = 0
    · rw [z]
      have a := flat_translated h.eq data.periods
        ((mul_le_mul_of_nonneg_left near two_pi_pos.le).trans hd)
      refine ⟨_,_,a.restrict (by linarith),?_⟩
      intro _
      simp only [Complex.ofReal_re]
      field_simp
      ring
    have start := data.flat_start h.eq (rad.trans hr) q.1
    have gap : |2*π*q.1-2*π*α| ≤ 2*π*H := by
      rw [← mul_sub,abs_mul,abs_of_pos two_pi_pos]
      exact mul_le_mul_of_nonneg_left near two_pi_pos.le
    have bd : (M+J*R+1)*|q.2|+M*|2*π*q.1-2*π*α| ≤ e :=
      add_le_add (mul_le_mul_of_nonneg_left rad (by positivity)) (mul_le_mul_of_nonneg_left gap pm.le)
    have st : WallTrial P (flatLaunch q.2) (flatLaunch q.2) 0 (2*π*q.1)
        (wallWidth b σ+6*σ) (d-d) e :=
      {start.weaken (D := d-d) (by linarith) with small := fun z hz => (start.small z hz).trans bd}
    obtain ⟨X,v,sol⟩ := solve (wall_divisors pe pz ha m.1).2 st
      (fun A v t E l u tr => h.uniform _ m.1 _ m.2 A v t E
        (by unfold wallWidth at l; linarith) u (tr.weaken (by linarith)))
      (by unfold wallWidth; linarith [h.ls]) (by unfold e; positivity) p h.unit pd
      (by linarith [h.fit]) err mv
    exact ⟨X,v,sol,fun eq => (z eq).elim⟩
  choose! X v sol using all
  exact ⟨X,v,sol⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
