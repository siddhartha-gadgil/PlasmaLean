/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRetract
public import PlasmaLean.Design.CircularWallPeriods

/-! # Conservation of the vacuum pairing from the two cut fluxes -/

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

variable {K X : Map3} {t x r b h : ℝ} {Ω : Set Space} {Y : Space → Space}
  {P Q : BoxPoint → Space} {W Z : BoxPoint → BoxPoint}

theorem chart_periods (tr : WindingTrace K X t x r b) (ak : AnalyticOnNhd ℝ K univ)
    (L : ℝ) (trace : ∀ q, Y (K q) = L • tr.X q) (vac : VacuumField Ω Y)
    (j : Joins h Ω (fun p => K p.2) P) (w : BoxFlux h W) :
    chartPair h Y P W = ∫ p in cutBox h, L*b*(W p).2.1 + L*tr.c*(W p).2.2 := by
  obtain ⟨u,au,px,py,split⟩ := period_split tr ak L
  rw [retract_pair vac j w,chartPair]
  simp_rw [trace,split]
  have c : ContinuousOn (fun p => L*b*(W p).2.1 + L*tr.c*(W p).2.2) (cutBox h) :=
    (continuousOn_const.mul w.cw.snd.fst).add (continuousOn_const.mul w.cw.snd.snd)
  rw [integral_add ((au.fderiv.continuous.continuousOn.clm_apply w.cw).integrableOn_compact
    (compact_cutBox h)) (c.integrableOn_compact (compact_cutBox h)),
    w.test u ⟨px,py⟩ (fun p _ => (au p trivial).contDiffAt),zero_add]

theorem vacuum_cuts (tr : WindingTrace K X t x r b) (ak : AnalyticOnNhd ℝ K univ)
    (L : ℝ) (trace : ∀ q, Y (K q) = L • tr.X q) (vac : VacuumField Ω Y)
    (jp : Joins h Ω (fun p => K p.2) P) (jq : Joins h Ω (fun p => K p.2) Q)
    (w : BoxFlux h W) (z : BoxFlux h Z) (cuts : SameCuts h W Z) :
    chartPair h Y P W = chartPair h Y Q Z := by
  rw [chart_periods tr ak L trace vac jp w,chart_periods tr ak L trace vac jq z]
  exact cuts.integral w.cw z.cw _ _

end Persist

end PlasmaLean.Circular.Construction.Flow
