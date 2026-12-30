/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingAuditLimit

/-! # Both quasiperiods of the full complex labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

private theorem from_shift {v x y : ℕ → ℂ} {a b : ℂ}
    (h : Tendsto x atTop (𝓝 a)) (k : Tendsto y atTop (𝓝 b))
    (e : ∀ n, x n = y n + 2*π*v n) :
    Tendsto v atTop (𝓝 (limUnder atTop v)) ∧ limUnder atTop v = (a-b)/(2*π) := by
  have p : (2:ℂ) * π ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  have l : Tendsto v atTop (𝓝 ((a-b)/(2*π))) := by
    refine ((h.sub k).div_const (2*π)).congr' ?_
    filter_upwards with n
    rw [e n,add_sub_cancel_left,mul_div_cancel_left₀ _ p]
  exact ⟨by rw [l.limUnder_eq]; exact l,l.limUnder_eq⟩

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

variable (h : u.Sequence w G)
include h

theorem periods (ht : t ∈ ball (0:ℂ) q.ρ) :
    Tendsto (fun n => (G n t).b) atTop (𝓝 (limit G t).b) ∧
    Tendsto (fun n => (G n t).c) atTop (𝓝 (limit G t).c) ∧
    (limit G t).b = ((limit G t).W (2*π,0) - (limit G t).W (0,0))/(2*π) ∧
    (limit G t).c = ((limit G t).W (0,2*π) - (limit G t).W (0,0))/(2*π) := by
  have k := (labels h ht).2
  have y := (k (0,0) (by simp [strip,positive q])).2.1
  have x := (k (2*π,0) (by simp [strip,positive q])).2.1
  have z := (k (0,2*π) (by simp [strip,positive q])).2.1
  have b := from_shift (v := fun n => (G n t).b) x y (fun n => by
    simpa only [zero_add] using ((h.st n).smooth.smooth _ ht).wa 0 0)
  have c := from_shift (v := fun n => (G n t).c) z y (fun n => by
    simpa only [zero_add] using ((h.st n).smooth.smooth _ ht).wu 0 0)
  exact ⟨b.1,c.1,b.2,c.2⟩

theorem real (ht : t ∈ ball (0:ℂ) q.ρ) (rt : t.im = 0) : (limit G t).real := by
  have r n := (h.st n).smooth.real _ ht rt
  have m (x y : ℝ) : ((x:ℂ),(y:ℂ)) ∈ strip (q.s/2) := by simp [strip,positive q]
  constructor
  · intro x y
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      (((labels h ht).1 _ (m x y)).2.1)) (tendsto_const_nhds.congr'
      (.of_forall fun n => ((r n).1 x y).symm))
  · intro x y
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      (((labels h ht).2 _ (m x y)).2.1)) (tendsto_const_nhds.congr'
      (.of_forall fun n => ((r n).2 x y).symm))

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
