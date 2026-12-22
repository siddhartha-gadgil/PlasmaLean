/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSelection

/-! # From translated curves to an exterior invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open CoilControl

structure WallTranslations (F : ℝ × ℝ → ℝ × ℝ) (a γ d h : ℝ) where
  c : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  X : ℝ → ℝ → ℝ → ℝ
  Y : ℝ → ℝ → ℝ → ℝ
  start : ∀ b ∈ wallFrequencies a γ d, c b 0 = a-b
  radial : ∀ b ∈ wallFrequencies a γ d, ContinuousOn (c b) (Icc 0 h)
  freq : ContinuousWithinAt (fun b => c b h) (wallFrequencies a γ d) a
  curve : ∀ b ∈ wallFrequencies a γ d, ∀ r ∈ Ioc 0 h,
    Function.Injective (X b r) ∧ Continuous (Y b r) ∧
    Function.Periodic (Y b r) (2*π) ∧ Y b r 0 = r ∧
    (∀ t, F (X b r t,Y b r t) =
      (X b r (t+2*π*b) + 2*π*c b r, Y b r (t+2*π*b) + u b r)) ∧
    (∃ t s, F (X b r t,Y b r t) = (X b r s,Y b r s))

theorem translated_wall {F : ℝ × ℝ → ℝ × ℝ} {a η : ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (center : ∀ x, (F (x,0)).2 = 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ d h : ℝ, 0 < d → 0 < h →
      ∀ w : WallTranslations F a γ d h,
      ∃ b ∈ wallFrequencies a γ d, Irrational b ∧ ∃ r ∈ Ioc 0 h,
        w.c b r = 0 ∧ w.u b r = 0 ∧
        (∀ t, F (w.X b r t,w.Y b r t) =
          (w.X b r (t+2*π*b),w.Y b r (t+2*π*b))) ∧
        ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ w.Y b r t := by
  obtain ⟨γ,pg,lg,pick⟩ := wall_selection hp ha
  refine ⟨γ,pg,lg,?_⟩
  intro d h pd ph w
  obtain ⟨b,mb,ib,r,mr,z⟩ := pick d h pd ph w.c w.start w.radial w.freq
  obtain ⟨inj,cy,per,pin,eq,t,s,hit⟩ := w.curve b mb r mr
  simp only [z,mul_zero,add_zero] at eq
  rw [eq,Prod.mk.injEq] at hit
  have val := hit.2
  rw [inj hit.1] at val
  have zero := add_left_cancel (val.trans (add_zero _).symm)
  simp only [zero,add_zero] at eq
  refine ⟨b,mb,ib,r,mr,z,zero,eq,graph_side cy per ib (by rw [pin]; exact mr.1) ?_⟩
  intro t ht
  have e := congrArg Prod.snd (eq t).symm
  rw [ht,center] at e
  exact e

end Persist

end PlasmaLean.Circular.Construction.Flow
