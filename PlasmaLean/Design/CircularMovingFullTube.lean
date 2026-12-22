/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeBox

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

variable {t m M β N μ r C D A B J Q x y L δ E : ℝ} {q : Plan} {S T : MetricSheet t m M β}

theorem Comparison.full_tube {s F freq : ℝ} (d : S.Comparison T q x y D A B J Q)
    (b : SampleBounds N μ r C) (sp : S.Periodic) (tp : T.Periodic)
    (room : q.s+2*q.r ≤ s) (small : 4*q.r ≤ 1) (rad : 4*q.r ≤ r)
    (pl : 0 ≤ L) (fy : |y| ≤ F) (ff : |freq| ≤ F)
    (cap : 2 ≤ q.L) (top : C + 81*(C*L*D) ≤ q.M)
    (e : pencilCap C L F + 2 ≤ q.B) (w : pencilCap C L F + 1 + 2*F ≤ q.B)
    (data : ∀ p ∈ strip s, S.SampleAt N μ p ∧ T.SampleAt N μ p ∧
      ‖T.sample p 0 1 - S.sample p 0 1‖ ≤ (x-y)*L ∧
      q.m + C*(4*q.r) + 81*(C*L*D) ≤ (S.twistCoef p).re) :
    d.pair.setup.Tube freq := by
  have pr := q.hr
  have reg {z v} (a : Box q s z v) : RegularAt S T z v := by
    obtain ⟨h,k,_⟩ := data _ a.mem
    exact ⟨a.jac,(b.control (z := z) (w := position v) h (a.mom.trans rad)
      (a.close.trans rad)).1,(b.control (z := z) (w := position v) k (a.mom.trans rad)
      (a.close.trans rad)).1,(b.control (z := z) (w := (v.1,0)) h (by simpa using b.pr.le)
      (a.close.trans rad)).1⟩
  have inside {u z v} (a : d.pair.setup.tube u z v) :
      u ∈ ball (0:ℂ) 4 ∧ dist v (z.1,0,1,0,0) ≤ q.r/2 ∧ Box q s z v := by
    have l : dist v ((flatLift u).state z) ≤ q.r/2 := a.2.2
    rw [flat_state] at l
    exact ⟨by rw [← d.radius]; exact a.1,l,box_of_dist room small a.2.1 (by linarith)⟩
  apply d.tube freq sp tp
  · intro z hz v hv
    exact reg (box_of_dist room small hz (by linarith))
  · intro u z v hv
    obtain ⟨hu,_,a⟩ := inside hv
    obtain ⟨h,k,lip,_⟩ := data _ a.mem
    exact ⟨a.size.trans cap,(a.mom.trans small).trans (by linarith),
      (b.twist d (z := z) h k (a.mom.trans rad) (a.close.trans rad) hu lip).2.trans top⟩
  · intro u i j v hv
    obtain ⟨hu,_,a⟩ := inside hv
    obtain ⟨h,k,lip,low⟩ := data _ a.mem
    exact b.lower d h k a.mom a.close rad hu lip low
  intro u z v hv
  obtain ⟨hu,distv,_⟩ := inside hv
  have ext (p) (hp : p ∈ ball v q.r) : Box q s z p :=
    box_of_dist room small hv.2.1 (by linarith [mem_ball.mp hp,dist_triangle p v (z.1,0,1,0,0)])
  have bd (p) (hp : p ∈ ball v q.r) := by
    have a := ext p hp
    obtain ⟨h,k,lip,_⟩ := data _ a.mem
    exact b.residual d (z := z) h k (a.mom.trans rad) (a.mom.trans small) hu lip fy pl ff
      a.first a.second a.size
  exact ⟨⟨fun p hp => (d.residual (reg (ext p hp)) freq).1.differentiableWithinAt,
    fun p hp => (bd p hp).1.trans e⟩,
    ⟨fun p hp => (d.residual (reg (ext p hp)) freq).2.differentiableWithinAt,
    fun p hp => (bd p hp).2.trans w⟩⟩

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
