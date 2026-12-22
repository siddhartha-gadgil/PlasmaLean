/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeBand
public import PlasmaLean.Design.CircularWallActionBand
public import PlasmaLean.Design.CircularWallMargins

/-! # Exterior accumulation for a canonical analytic return without twist -/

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

theorem CanonicalTube.accumulation {P : Angles → Angles} {F : Plane → Plane}
    {α ζ w N J R r l : ℝ} (h : CanonicalTube P F α w N J R) (pw : 0 < w)
    (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r))
    (ar : Preserves (band (fun _ => 0) r) F (fun _ => 1)) (pl : 0 < l) (le : l ≤ r)
    (safe : MapsTo F (band (fun _ => 0) l) (band (fun _ => 0) r)) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ : ℝ, 0 < τ →
      ∃ (β y m : ℝ) (X : ℂ → Angles), Irrational β ∧ (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧ |β-α| < τ ∧ 0 < y ∧ 0 < m ∧
        WallTrial P (flatLaunch y) X 0 (2*π*β) B τ 0 ∧
        (∀ z : ℂ, |z.im| < B → P (X z) = X (z+((2*π*β:ℝ):ℂ)) ∧
          ‖X z-((z,0):Angles)‖ < τ ∧ ‖deriv X z-(1,0)‖ < τ) ∧
        ∀ t : ℝ, m ≤ (X t).2.re := by
  obtain ⟨η,pe,_,next⟩ := wall_invariant pz ha
  let σ := min 1 (w/20)
  have p : 0 < σ := by unfold σ; positivity
  have u := min_le_left (1:ℝ) (w/20)
  have fit : wallWidth (2*σ) σ+6*σ ≤ w := by
    unfold wallWidth
    linarith [show σ ≤ w/20 from min_le_right _ _]
  have hn := h.pn
  have hm := hn.trans (le_self_pow₀ (by linarith : 1 ≤ N) (by norm_num : 4 ≠ 0))
  have tend : Tendsto (fun x => N^4*pinCost x (min η ζ/2) σ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have c : Continuous (fun x => N^4*pinCost x (min η ζ/2) σ) := by unfold pinCost; fun_prop
    simpa [pinCost] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have all : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1/4 ∧
      N^4*pinCost x (min η ζ/2) σ < 1/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      tend.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x a b c
    exact ⟨a,b,c⟩
  obtain ⟨ε,ep,es,small⟩ := all.exists
  obtain ⟨K,L,hk,hl,build⟩ := next hm ep.le es.le p u small.le
  have pb : 0 < wallWidth (2*σ) σ := by unfold wallWidth; positivity
  refine ⟨_,pb,?_⟩
  intro τ pt
  obtain ⟨d,H,pd,ph,de,dr,hd,ang,ins,close,tiny,err,mv⟩ :=
    wall_margins hm ep es.le p h.pj h.pr pl pt hk hl
  have data := h.band_data (η := η) p u (by linarith) p u fit ep es.le pd ph de dr hd
  have hit := h.action_band pw af ar le safe ins data.cap pb (η := η)
  obtain ⟨β,mb,ib,y,ny,X,tr,eq,m,pm,pos⟩ :=
    build data (by linarith) ang tiny err mv h.agree hit
  have ret : ∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3 := by
    rcases mb with e|⟨freq,_⟩
    · exact ⟨ζ,pz,by rwa [e]⟩
    exact ⟨η,pe,freq⟩
  have near : |β-α| < τ := by
    rcases mb with e|⟨_,a,b⟩
    · simpa [e] using pt
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨β,y,m,X,ib,ret,near,ny.1,pm,tr.weaken (by linarith),?_,pos⟩
  intro z hz
  refine ⟨eq z hz,?_,?_⟩
  · have a : ‖flatLaunch y z - ((z,0):Angles)‖ = |y| := by
      simp [flatLaunch,Prod.norm_def]
    have bd := norm_sub_le_norm_sub_add_norm_sub (X z) (flatLaunch y z) ((z,0):Angles)
    rw [a,abs_of_pos ny.1] at bd
    linarith [tr.near z hz,ny.2]
  · have slope := tr.slope z hz
    rw [flatLaunch_deriv] at slope
    linarith

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
