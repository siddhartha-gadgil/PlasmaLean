/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRelabel

/-! # Identifying the central graph despite distortion of the angular label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric Real

open Set PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet

variable {t m M β : ℝ} (S : MetricSheet t m M β)

theorem recover {y : ℝ} (pm : 0 < m) (pM : 0 < M)
    (wide : ∃ G : TiltGraph (S.g.H t) (S.g.V t) (1/4) 4 y 0, ∀ z, (z,G.mom z) ∈ S.U.S)
    {b : ℝ} (reg : S.relative.AnalyticPeriod y b) : S.U.HasPeriod y 0 := by
  obtain ⟨G,hG⟩ := wide
  obtain ⟨k,hk,_⟩ := reg
  let g : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y (b+β) := S.aff.unshift k
  have hg : ∀ z, (z,g.mom z) ∈ S.U.S := S.aff.unshift_inside S.U k hk
  let W : TiltGraph (S.g.H t) (S.g.V t) (1/4) 4 y (b+β) :=
    ⟨g.F,g.A,g.c,g.cf,g.ca,g.fa,g.fu,g.pa,g.pu,fun z =>
      ⟨(by norm_num : (1:ℝ)/4 ≤ 1/2).trans (g.bound z).1,
        (g.bound z).2.trans (by norm_num)⟩,g.hj,g.flow⟩
  have curv : TiltGraph.Curvature G W m M :=
    ⟨fun z p hp => S.U.diff z p (S.U.segment z _ _ (hG z) (hg z) p hp),
      fun z p hp => S.U.curv z p (S.U.segment z _ _ (hG z) (hg z) p hp)⟩
  have e := (G.quadratic W (by norm_num) pm pM curv).1
  rw [sub_self,mul_zero,sub_zero] at e
  have eq : b+β = 0 := by
    by_contra bad
    exact (not_lt_of_ge e) (mul_pos (by positivity) (sq_pos_of_ne_zero bad))
  have h : S.U.HasPeriod y (b+β) := ⟨g,hg⟩
  rwa [eq] at h

theorem central_relabel {K B : Map3} {u x y r s : ℝ}
    (a : WindingTrace K B u x r β) (b : WindingTrace K B (t+u) y s 0)
    (ak : AnalyticOnNhd ℝ K univ) {g : Label} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : ℝ × ℝ, a.A (g q,q.2) = q.1)
    (left : ∀ q : ℝ × ℝ, g (a.A q,q.2) = q.1)
    (eq : S.g = induced (K ∘ relabel g) (a.X ∘ relabel g))
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (le : S.r ≤ s) (pm : 0 < m) (pM : 0 < M) {p : ℝ}
    (reg : S.relative.AnalyticPeriod y p) : S.U.HasPeriod y 0 := by
  have tr := relabel_trace a b ak ag right left (relabel_jac a b ag right)
  rw [add_sub_cancel_right] at tr
  refine S.recover pm pM (S.central_trace eq ?_ tr le) reg
  intro z
  have dr : DifferentiableAt ℝ (relabel g) z :=
    ((ag z trivial).prod analyticAt_snd).differentiableAt
  have rev : DifferentiableAt ℝ (relabel a.A) (relabel g z) :=
    ((a.aa _ trivial).prod analyticAt_snd).differentiableAt
  have iden : relabel a.A ∘ relabel g = id := funext fun u => Prod.ext (right u) rfl
  have h := fderiv_comp z rev dr
  rw [iden,fderiv_id] at h
  rw [fderiv_comp z (ak _ trivial).differentiableAt dr]
  exact (imm _).comp (Function.LeftInverse.injective (g := fderiv ℝ (relabel a.A) (relabel g z))
    (fun v => DFunLike.congr_fun h.symm v))

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
