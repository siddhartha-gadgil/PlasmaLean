/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingAuto

/-! # Secants with the local mean curvature retained -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

open JetData

variable {t m M β D C r R f x y : ℝ} {S T : MetricSheet t m M β}

/-- The absolute meridional coefficient, obtained by restoring the common
middle period β. The left sheet is denoted S, its slope by y. -/
def theta (S : MetricSheet t m M β) (f : ℝ) := S.relative.period f + β

/-- The curvature here is measured on the unshifted relative section P = 0,
at the actual pressure drop. -/
def qmean (S : MetricSheet t m M β) := (mean S.twistCoef).re

theorem period (p : S.PreparedPair T D C r R f x y)
    (pm : 0 < m) (pM : 0 < M) (width : x-y ≤ D) (close : |y-f| ≤ D) :
    0 < qmean S ∧ 1/qmean S ∈ Icc r R ∧
      |(theta T f - theta S f)/(x-y) + 1/qmean S| ≤ C*D := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,tube,ms,mt⟩ := p
  have eq : qmean S = Q := by rw [qmean,d.average,Complex.ofReal_re]
  rw [eq]
  refine ⟨pq,⟨lo,hi⟩,?_⟩
  have pos := div_pos (sub_pos.mpr d.lt) d.pd
  have left : d.pair.setup.Compatible 1 S.relative.U :=
    S.compatible rfl (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,
      MetricSheet.Comparison.pair,pencil_one,MetricSheet.H])
      (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,
        MetricSheet.Comparison.pair,pencil_one,MetricSheet.V]) ms
  have right : d.pair.setup.Compatible (1+(x-y)/D) T.relative.U :=
    T.compatible rfl (by funext z v; simp only [GaugePair.setup,flatSetup,pencilField,
      MetricSheet.Comparison.pair,Complex.ofReal_add,Complex.ofReal_one,pencil_next pos,MetricSheet.H])
      (by funext z v; simp only [GaugePair.setup,flatSetup,pencilField,
        MetricSheet.Comparison.pair,Complex.ofReal_add,Complex.ofReal_one,pencil_next pos,MetricSheet.V]) mt
  have e := d.pair.bounds close
  obtain ⟨G,i,s,up⟩ := Setup.iterate (e.initial he hv) (tube.prepared w)
  have h : d.pair.setup.Sequence w G := ⟨i,s,up⟩
  have seed : ∀ z ∈ ball (0:ℂ) q.ρ, (d.pair.setup.seed z).b = 0 := fun _ _ => rfl
  obtain ⟨F,hol,lim,graph⟩ := h.period_graph seed
  have val (L : GaugeSurface m M) (z : ℝ) (hz : 1 ≤ z) (le : z ≤ 2)
      (c : d.pair.setup.Compatible z L.U) : (F z).re = L.period f := by
    have mem : (z:ℂ) ∈ ball (0:ℂ) q.ρ := by
      rw [d.radius,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < z)]
      linarith
    have g : L.AnalyticPeriod f (F z).re := graph
      (by funext a; exact Complex.ofReal_re a.1) mem c
    exact (L.period_eq pm pM (L.of_analytic g)).symm
  have a := val S.relative 1 le_rfl (by norm_num) left
  have b := val T.relative (1+(x-y)/D) (by linarith)
    (by linarith [(div_le_one d.pd).mpr width]) right
  rw [Complex.ofReal_one] at a
  rw [Complex.ofReal_add,Complex.ofReal_one] at b
  have bd (z : ℂ) (hz : z ∈ ball (0:ℂ) 4) :
      ‖F z - (0-((y:ℂ)-f)/Q + (z-1)*((-(D*(1/Q)):ℝ):ℂ))‖ ≤ C*D^2 := by
    rw [← d.radius] at hz
    rw [show 0 - ((y:ℂ)-f)/Q + (z-1)*((-(D*(1/Q)):ℝ):ℂ) =
        0 - ((y:ℂ)+(z-1)*D-f)/Q by push_cast; ring]
    exact (h.period_affine pq seed (e.firstBounds w) hz (lim _ hz).2).trans cost
  have dp := d.pd
  have z := (Complex.abs_re_le_norm _).trans (pencil_compare dp (sub_pos.mpr d.lt)
    width (hol.mono (ball_subset_ball d.radius.ge)) bd)
  rw [Complex.sub_re,Complex.sub_re,b,a,← Complex.ofReal_mul,Complex.ofReal_re,
    show (x-y)/D * -(D*(1/Q)) = -((x-y)*(1/Q)) by field_simp] at z
  have xy := sub_pos.mpr d.lt
  rw [theta,theta,add_sub_add_right_eq_sub,show
    (T.relative.period f - S.relative.period f)/(x-y) + 1/Q =
    (T.relative.period f - S.relative.period f - -((x-y)*(1/Q))) / (x-y) by field_simp; ring,
    abs_div,abs_of_pos xy,div_le_iff₀ xy]
  linarith

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
