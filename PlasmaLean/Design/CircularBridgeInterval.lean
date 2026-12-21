/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeClosed
public import PlasmaLean.Design.CircularBridgeOrder

/-! # Interpolation on a neighborhood of a Diophantine seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def patch (a γ R : ℝ) := retained (γ/2) 3 ∩ Icc (a-R) (a+R)

structure Bridge (a γ R : ℝ) where
  r : ℝ
  pos : 0 < r
  small : r ≤ R
  pick : ∀ x ∈ Icc (a-r) (a+r), Bracket (patch a γ R) x

variable {a γ R : ℝ}

theorem bridge_exists (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1) (hr : 0 < R) :
    Nonempty (Bridge a γ R) := by
  obtain ⟨h,⟨⟨u,hu,mu⟩,⟨l,hl,ml⟩⟩,small⟩ := ((retained_sides hp hg ha
    (by norm_num : 1+2 ≤ 3)).and ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)).exists
  let r := min (a-l) (u-a)
  have pr : 0 < r := lt_min (sub_pos.mpr hl.2) (sub_pos.mpr hu.1)
  have sr : r ≤ R := (min_le_left _ _).trans (by linarith [hl.1])
  have left : l ∈ patch a γ R := ⟨ml,by constructor <;> linarith [hl.1,hl.2]⟩
  have right : u ∈ patch a γ R := ⟨mu,by constructor <;> linarith [hu.1,hu.2]⟩
  have cl : IsClosed (patch a γ R) := (retained_closed _ _).inter isClosed_Icc
  refine ⟨r,pr,sr,fun x hx => Classical.choice ?_⟩
  have mid : x ∈ Icc l u := by
    have l1 : r ≤ a-l := min_le_left _ _
    have l2 : r ≤ u-a := min_le_right _ _
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨p,hp',q,hq,mem,low,high⟩ := bracket cl left right mid
  exact ⟨p,q,hp'.1,hq.1,mem,low,high⟩

namespace Bridge
variable (d : Bridge a γ R)

def extend (b : ℝ → ℝ → ℝ) (x t : ℝ) :=
  if h : x ∈ Icc (a-d.r) (a+d.r) then (d.pick x h).eval (fun z => b z t) else 0

theorem at_point (b : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (a-d.r) (a+d.r)) (t : ℝ) :
    d.extend b x t = (d.pick x hx).eval (fun z => b z t) := by simp [extend,hx]

theorem fixed (b : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (a-d.r) (a+d.r))
    (mem : x ∈ retained (γ/2) 3) : d.extend b x = b x := by
  funext t
  rw [d.at_point b hx]
  exact Bracket.agree _ _ ⟨mem,by constructor <;> linarith [d.small,hx.1,hx.2]⟩

end Bridge

end PlasmaLean.Circular.CoilControl
