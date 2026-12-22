/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWindow

/-! # Joint continuity on the retained frequencies and launch interval -/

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

theorem wall_window_continuous (pe : 0 < η) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (hm : 2 ≤ M) (he : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε (min η ζ/2) s ≤ 1/4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {P : Angles → Angles} {H b σ J R d : ℝ},
      WallBand P α η H M ε s b σ J R d →
      wallMove M L*J*(3*d) ≤ σ^42/2^44 →
      ∀ (X : Plane → ℂ → Angles) (v : Plane → Angles),
        (∀ q ∈ wallWindow α η H,
          WallTrial P (flatLaunch q.2) (X q) (v q) (2*π*q.1) (wallWidth b σ) d 0) →
        ContinuousOn v (wallWindow α η H) := by
  obtain ⟨L,hl,cont⟩ := wall_continuity hm (half_pos (lt_min pe pz)) he sm ps us small
  refine ⟨L,hl,?_⟩
  intro P H b σ J R d h tiny X v sol q mq
  have p := h.p
  have pd := h.pd
  have low : b+6*σ ≤ wallWidth b σ := by unfold wallWidth; linarith
  have high : wallWidth b σ ≤ wallWidth b σ+6*σ := by linarith
  have data := h.uniform _ mq.1 _ mq.2 _ _ _ _ low high ((sol q mq).weaken (by linarith))
  let w := fun i : Plane => ((0,((i.2-q.2:ℝ):ℂ)) : Angles)
  have hw : Tendsto w (𝓝[wallWindow α η H] q) (𝓝 0) := by
    have c : Continuous w := by unfold w; fun_prop
    have e : w q = 0 := by ext1 <;> simp [w]
    exact e ▸ (c.continuousWithinAt (s := wallWindow α η H) (x := q)).tendsto
  have ho : Tendsto (fun i : Plane => 2*π*i.1) (𝓝[wallWindow α η H] q) (𝓝 (2*π*q.1)) :=
    (continuous_const.mul continuous_fst).continuousWithinAt
  apply cont h.ls p h.unit pd h.fit tiny (sol q mq) data hw ho
  filter_upwards [self_mem_nhdsWithin] with i mi
  obtain ⟨irr,lb⟩ := wall_divisors pe pz ha mi.1
  have shift : (fun t => flatLaunch q.2 t+w i) = flatLaunch i.2 := by
    funext t
    ext1 <;> simp [flatLaunch,w]
  rw [shift]
  exact ⟨by simp [RealPair,w],lb,irr,⟨X i,sol i mi⟩,fun A r t E l u tr =>
    h.uniform _ mi.1 _ mi.2 A r t E l (u.trans high) tr⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
