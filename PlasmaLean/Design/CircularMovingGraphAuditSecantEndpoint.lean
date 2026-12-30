/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantMomentum

/-! # Endpoint estimates for a moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

open JetData

/-- An actual analytic graph on the specified positive branch realizes
the period and has the indicated uniform momentum error. -/
def Accurate {m M : ℝ} (S : GaugeSurface m M) (f D C : ℝ) : Prop :=
  ∃ g : TiltGraph S.H S.V (1/2) 2 f (S.period f),
    (∀ z, (z,g.mom z) ∈ S.U.S) ∧
    AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
    ∀ z, |g.mom z - S.period f| ≤ C*D^2

theorem endpoint {q : Plan} {x y D A B J Q f m M C X R s u : ℝ}
    (g : GaugePair q x y D A B J Q) (w : Allowed q f) (pm : 0 < m) (pM : 0 < M)
    (pq : 0 < Q) (hi : 1/Q ≤ R) (close : |y-f| ≤ D)
    (he : 81*A*D^2 ≤ q.e) (hv : 81*B*D^2+6*D ≤ q.e)
    (cost : q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2)
    (first : 2*((w.atStep 0).slope (81*A+81*A) * D^2 +
      2*q.run.budget.tailFactor*q.e^2) ≤ C*D^2)
    (tube : g.setup.Tube f) (pc : 0 ≤ C) (unit : D ≤ 1)
    (scale : 2*q.run.budget.D*q.e ≤ X*D)
    (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ) (S : GaugeSurface m M)
    (comp : g.setup.Compatible s S.U) (base : y+(s-1)*D = u)
    (near : |u-f| ≤ D) :
    Accurate S f D (C+2*((C+R)*X)) := by
  have e := g.bounds close
  obtain ⟨G,i,st,up⟩ := Setup.iterate (e.initial he hv) (tube.prepared w)
  have h : g.setup.Sequence w G := ⟨i,st,up⟩
  have seed : ∀ z ∈ ball (0:ℂ) q.ρ, (g.setup.seed z).b = 0 := fun _ _ => rfl
  obtain ⟨F,_,lim⟩ := h.period_limit seed
  have c := (h.period_affine pq seed (e.firstBounds w) hs (lim _ hs).2).trans cost
  rw [show ((y:ℂ)+((s:ℂ)-1)*D-f) = ((u-f:ℝ):ℂ) by rw [← base]; push_cast; ring,
    ← Complex.ofReal_div,zero_sub,sub_neg_eq_add] at c
  have z := (Complex.abs_re_le_norm _).trans c
  rw [Complex.add_re,Complex.ofReal_re] at z
  have dp := g.pd
  have sz : |(F s).re| ≤ (C+R)*D := by
    have b : |(u-f)/Q| ≤ R*D := by
      rw [abs_div,abs_of_pos pq,show |u-f|/Q = (1/Q)*|u-f| by ring]
      exact mul_le_mul hi near (abs_nonneg _) ((one_div_pos.mpr pq).le.trans hi)
    have a := abs_sub ((F s).re + (u-f)/Q) ((u-f)/Q)
    rw [add_sub_cancel_right] at a
    linarith [mul_le_mul_of_nonneg_left (show D^2 ≤ D by nlinarith) pc]
  have init : g.setup.seed = flatLift := rfl
  obtain ⟨k,ins,af,aa,bnd⟩ := graph h init hs comp (lim _ hs).2
    (h.first_column init (e.firstBounds w) hs)
    (show _ ≤ C*D^2/2 by linarith) sz scale
  have per := S.period_eq (f := f) pm pM (b := (F s).re) ⟨k,ins⟩
  unfold Accurate
  rw [per]
  exact ⟨k,ins,af,aa,fun z => (bnd z).trans_eq (by ring)⟩

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
