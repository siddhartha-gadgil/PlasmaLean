/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallChartAnalytic
public import PlasmaLean.Design.CircularWallChartDet

/-! # Normalizing a variable invariant area density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist

theorem normalize_area {F : Plane → Plane} {ρ : Plane → ℝ} {α r : ℝ}
    (pr : 0 < r) (af : AnalyticOnNhd ℝ F (flatBand r)) (df : degree F)
    (eq : ∀ t, F (t,0) = (t+2*π*α,0))
    (a : AnalyticOnNhd ℝ ρ (flatBand r)) (pos : ∀ x ∈ flatBand r, 0 < ρ x)
    (per : Function.Periodic ρ ((2*π,0):Plane))
    (law : ∀ x ∈ flatBand r, ρ (F x) * (fderiv ℝ F x).det = ρ x) :
    ∃ (D G : Plane → Plane) (s : ℝ), 0 < s ∧ degree D ∧ degree G ∧
      AnalyticOnNhd ℝ D (flatBand s) ∧ AnalyticOnNhd ℝ G (flatBand s) ∧
      (∀ t, D (t,0) = (t,0)) ∧ (∀ t, G (t,0) = (t+2*π*α,0)) ∧
      (∀ x ∈ flatBand s, (fderiv ℝ G x).det = 1) ∧
      (∀ x ∈ flatBand s, (D x).1 = x.1 ∧ (0 < x.2 → 0 < (D x).2)) ∧
      ∀ x ∈ flatBand s, G x ∈ flatBand s → F (D x) = D (G x) := by
  let C := densityChart ρ
  have dc := densityChart_degree per
  have inj := densityChart_inj a pos
  obtain ⟨t,pt,le,ac⟩ := densityChart_analytic pr a per
  have sub := flat_mono le
  obtain ⟨u,pu,du,safe⟩ := safe_flat pt pt df (af.mono sub) (fun t => by rw [eq])
  obtain ⟨v,D,pv,dd,ad,ins,inv,fix⟩ :=
    inverse_band pu (ac.mono (flat_mono du)) dc (inj.mono ((flat_mono du).trans sub))
      (fun x hx => by rw [densityChart_det a (sub (flat_mono du hx))]
                      exact (pos _ (sub (flat_mono du hx))).ne') (densityChart_zero ρ)
  let G := C ∘ F ∘ D
  have inside (x) (hx : x ∈ flatBand v) := flat_mono du (ins hx)
  have image (x) (hx : x ∈ flatBand v) := safe (ins hx)
  refine ⟨D,G,v,pv,dd,?_,ad,?_,fix,?_,?_,?_,?_⟩
  · intro x
    simp only [G,C,Function.comp_apply,dd x,df (D x),dc (F (D x))]
  · intro x hx
    exact (ac _ (image x hx)).comp (f := F ∘ D) ((af _ (sub (inside x hx))).comp (ad x hx))
  · intro x
    simp only [G,C,Function.comp_apply,fix,eq,densityChart_zero]
  · intro x hx
    exact chart_det (ac _ (inside x hx)).differentiableAt
      (ac _ (image x hx)).differentiableAt (af _ (sub (inside x hx))).differentiableAt
      (ad x hx).differentiableAt
      (((band_open continuous_const v).eventually_mem hx).mono inv)
      (densityChart_det a (sub (inside x hx))) (densityChart_det a (sub (image x hx)))
      (law _ (sub (inside x hx)))
  · intro x hx
    refine ⟨(show (densityChart ρ (D x)).1 = x.1 from congrArg Prod.fst (inv x hx)),fun hp => (densityChart_pos a pos (sub (inside x hx))).mp ?_⟩
    rwa [inv x hx]
  · intro x hx gx
    exact inj (sub (image x hx)) (sub (inside _ gx)) (inv _ gx).symm

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
