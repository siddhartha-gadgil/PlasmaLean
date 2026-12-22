/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMargin
public import PlasmaLean.Design.CircularMovingMetric
public import PlasmaLean.Design.CircularMovingTranslate

/-! # Restoring the original Hamiltonian and the absolute period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData







structure MetricSheet (t m M β : ℝ) where
  g : MetricData
  f : ComplexMetric
  ext : f.Extends g
  F : Label
  c : ℝ
  aff : AffinePotential F β c
  P : Angular
  Q : Angular
  lift : ComplexMetric.LiftPotential P Q F
  U : Domain (g.H t) (g.V t) m M
  r : ℝ
  pos : 0 < r
  safe : U.S = g.safe t r

namespace MetricSheet

variable {t m M β : ℝ} (S : MetricSheet t m M β)

def absolute : GaugeSurface m M := ⟨_,_,S.U⟩
def relative : GaugeSurface m M := ⟨_,_,S.U.shift S.aff.an⟩

theorem central {b : ℝ} (h : S.U.HasPeriod b 0) : S.relative.U.HasPeriod b (-β) := by
  obtain ⟨g,ran⟩ := h
  rw [← zero_sub]
  exact ⟨S.aff.shift g,S.aff.shift_inside S.U g ran⟩

theorem restore {b : ℝ} (h : S.relative.AnalyticPeriod b (-β)) :
    S.absolute.AnalyticPeriod b 0 := by
  obtain ⟨g,ran,af,aa⟩ := h
  have e : S.absolute.AnalyticPeriod b (-β+β) :=
    ⟨S.aff.unshift g,S.aff.unshift_inside S.U g ran,S.aff.unshift_analytic (H := S.g.H t) (V := S.g.V t) g af aa⟩
  rwa [neg_add_cancel] at e

theorem compatible {q : Plan} {u : Setup q} {a : ℝ}
    (seed : u.seed = flatLift) (h : u.H a = S.f.relativeH t S.P S.Q)
    (v : u.V a = S.f.relativeV t S.P) (margin : S.g.ShiftMargin t q.r S.r S.F) :
    u.Compatible a S.relative.U := by
  intro z w near hx _ hj _ hw
  rw [seed] at near
  have hp := flat_momentum (q := q) near
  have ins := margin (w.1.re,z.2) _ hp
  have hd : 0 < S.g.disc t (w.1.re,z.2)
      ((Setup.momentum w).re + fderiv ℝ S.F (w.1.re,z.2) (1,0)) :=
    (sq_pos_of_pos S.pos).trans_le ins
  have im : (Setup.momentum w).im = 0 := by simp [Setup.momentum,Complex.div_im,hj,hw]
  rw [h,v]
  refine ⟨?_,ComplexMetric.relative_trace S.ext S.lift t z w.1 (Setup.momentum w) hx im hd⟩
  rw [← S.safe] at ins
  exact ins

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
