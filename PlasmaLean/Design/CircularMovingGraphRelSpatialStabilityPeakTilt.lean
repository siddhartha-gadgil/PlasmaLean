/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFirstColumn
public import PlasmaLean.Design.CircularMovingStrong

/-! # Bounding the full tilt speed by the cancelling period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

variable {H V : Ham} {m M x y b E d : ℝ}

theorem Domain.speed_upper (U : Domain H V m M) (pm : 0 < m)
    {z : ℝ × ℝ} {u v : ℝ} (hu : (z,u) ∈ U.S) (hv : (z,v) ∈ U.S) :
    |V z v - V z u| ≤ M * |v-u| := by
  have aux (a b : ℝ) (ha : (z,a) ∈ U.S) (hb : (z,b) ∈ U.S) (lt : a < b) :
      |V z b - V z a| ≤ M * |b-a| := by
    have inside (p) (hp : p ∈ Icc a b) : (z,p) ∈ U.S :=
      U.segment z a b ha hb p (by rwa [uIcc_of_le lt.le])
    have dv : DifferentiableOn ℝ (V z) (Icc a b) := by
      intro p hp
      obtain ⟨_,h,_⟩ := U.curv z p (inside p hp)
      exact h.differentiableAt.differentiableWithinAt
    obtain ⟨p,hp,e⟩ := exists_deriv_eq_slope (V z) lt dv.continuousOn (dv.mono Ioo_subset_Icc_self)
    obtain ⟨d,hd,md,md'⟩ := U.curv z p (inside p (Ioo_subset_Icc_self hp))
    rw [← (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e,hd.deriv,abs_mul,abs_of_pos (pm.trans_le md)]
    exact mul_le_mul_of_nonneg_right md' (abs_nonneg _)
  rcases lt_trichotomy u v with lt|rfl|gt
  · exact aux u v hu hv lt
  · simp
  · rw [abs_sub_comm v u,abs_sub_comm (V z v)]
    exact aux v u hv hu gt

namespace Setup
variable {q : Plan} {u : Setup q} {m M D A B J Q K f s x β : ℝ}
  {w : Allowed q f} {t : ℂ → ℂ} {Q₀ : Angular} {S : GaugeSurface m M}

def ControlledTilt (S : GaugeSurface m M) (f x β : ℝ) :=
  ∃ g : TiltGraph S.H S.V (1/2) 2 f (-β), (∀ z, (z,g.mom z) ∈ S.U.S) ∧
    AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
    ∀ z, |S.V z (g.mom z)-x| ≤ (3*M + m/3)*|β|

theorem SeedBounds.controlled_tilt (e : u.SeedBounds f D A B J K Q t Q₀)
    (pm : 0 < m) (pM : 0 < M) (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ)
    (comp : u.Compatible s S.U) (drift : t s = (x:ℂ)-f)
    (seed : u.seed = flatLift) (init : u.Initial f) (prep : u.Prepared w)
    (per : S.period f = -β)
    (margin : 2*((w.atStep 0).slope (A+A) * D^2 + 2*q.run.budget.tailFactor*q.e^2) ≤ |β|)
    (gap : B*D^2 < m*(|β|/3)) : ControlledTilt S f x β := by
  obtain ⟨G,i,st,up⟩ := iterate init prep
  have h : u.Sequence w G := ⟨i,st,up⟩
  obtain ⟨F,_,lim⟩ := h.period_limit (b := 0) (by rw [seed]; exact fun _ _ => rfl)
  have l := (lim _ hs).2
  have initX : slice (u.seed s).X = Prod.fst := by rw [seed]; funext z; exact Complex.ofReal_re z.1
  obtain ⟨g,ins,_⟩ := h.analytic_graph strip_analytic initX hs comp
    (Complex.continuous_re.continuousAt.tendsto.comp l)
  have eq := (S.period_eq pm pM (f := f) (b := (F s).re) ⟨g,ins⟩).symm.trans per
  obtain ⟨k,inside,af,aa,upper⟩ := h.momentum_upper seed hs comp l
    (h.first_column seed (e.firstBounds w) hs) (by rwa [eq,abs_neg])
  have vel := e.real_velocity hs comp drift
  unfold ControlledTilt
  rw [← eq]
  refine ⟨k,inside,af,aa,?_⟩
  intro z
  have l := S.U.speed_upper pm (vel z).1 (inside z)
  rw [sub_zero] at l
  have b := vel z
  refine (abs_sub_le _ (S.V z 0) _).trans
    ((add_le_add (l.trans (mul_le_mul_of_nonneg_left (upper z) pM.le)) b.2).trans ?_)
  rw [eq,abs_neg]
  linarith

end Setup

namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)

variable {T : MetricSheet t m M β} {D C r R freq x y : ℝ}

theorem StrongPair.controlled_tilt {S : MetricSheet t m M β} (p : S.StrongPair T D C r R freq x y)
    (pm : 0 < m) (pM : 0 < M) (close : |y-freq| ≤ D)
    (per : S.relative.period freq = -β) : Setup.ControlledTilt S.relative freq y β := by
  obtain ⟨q,A,B,J,Q,d,w,_,_,_,he,hv,_,margin,gap,tube,ms,_⟩ := p
  have e := d.pair.bounds close
  have mem : ((1:ℝ):ℂ) ∈ ball (0:ℂ) q.ρ := by rw [d.radius]; norm_num [mem_ball]
  refine e.controlled_tilt pm pM mem ?_ (by simp) rfl (e.initial he hv)
    (tube.prepared w) per margin gap
  exact S.compatible rfl (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,Comparison.pair,H])
    (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,Comparison.pair,V]) ms

end MetricSheet

end PlasmaLean.Circular.CoilControl.Newton
