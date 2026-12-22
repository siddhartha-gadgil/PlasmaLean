/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnalyticAccumulation

/-! # An analytic inverse on a flat periodic band -/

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

abbrev flatBand := band (fun _ => 0)

theorem flat_shift {r : ℝ} : Function.Periodic (fun x => x ∈ flatBand r) ((2*π,0):Plane) :=
  fun x => by simp [flatBand,band]

theorem flat_cover {S : Set Plane} (op : IsOpen S) (mem : ∀ x : ℝ, (x,0) ∈ S)
    (per : Function.Periodic (fun y => y ∈ S) ((2*π,0):Plane)) :
    ∃ r : ℝ, 0 < r ∧ flatBand r ⊆ S := by
  obtain ⟨r,pr,sub⟩ := band_subset (f := fun _ => 0) op continuous_const (fun _ => rfl)
    (fun x => ⟨_,mem x,0,by simp⟩)
  refine ⟨r,pr,fun y hy => ?_⟩
  obtain ⟨x,hx,k,rfl⟩ := sub hy
  exact (per.zsmul k x).mpr hx

theorem inverse_band {C : Plane → Plane} {r : ℝ} (pr : 0 < r)
    (af : AnalyticOnNhd ℝ C (flatBand r)) (df : degree C) (inj : InjOn C (flatBand r))
    (det : ∀ x ∈ flatBand r, (fderiv ℝ C x).det ≠ 0) (fix : ∀ x, C (x,0) = (x,0)) :
    ∃ (s : ℝ) (D : Plane → Plane), 0 < s ∧ degree D ∧ AnalyticOnNhd ℝ D (flatBand s) ∧
      MapsTo D (flatBand s) (flatBand r) ∧ (∀ y ∈ flatBand s, C (D y) = y) ∧
      ∀ x, D (x,0) = (x,0) := by
  have op := band_open (f := fun _ => 0) continuous_const r
  let S := flatBand r
  let U := C '' S
  have loc (y) (hy : y ∈ U) :
      U ∈ 𝓝 y ∧ AnalyticAt ℝ (Function.invFunOn C S) y := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨g,a,h,k⟩ := inverse_chart (af x hx) (det x hx)
    have m := op.mem_nhds hx
    rw [← h.self_of_nhds] at m
    constructor
    · filter_upwards [k,a.continuousAt.tendsto.eventually m] with z e mz
      exact ⟨g z,mz,e⟩
    · apply a.congr
      filter_upwards [k,a.continuousAt.tendsto.eventually m] with z e mz
      exact (inj.leftInvOn_invFunOn mz).symm.trans (congrArg _ e)
  let p : Plane := (2*π,0)
  have per : Function.Periodic (fun y => y ∈ U) p := by
    intro y
    apply propext
    constructor
    · rintro ⟨x,hx,e⟩
      refine ⟨x-p,(flat_shift (x-p)).mp (by change x-p+p ∈ S; simpa),?_⟩
      apply add_right_cancel (b := p)
      rw [← df,sub_add_cancel,e]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+p,(flat_shift x).mpr hx,df x⟩
  have ins (x : ℝ) : (x,0) ∈ S := by simpa [S,flatBand,band] using pr
  obtain ⟨s,ps,sub⟩ := flat_cover (isOpen_iff_mem_nhds.mpr fun y hy => (loc y hy).1)
    (fun x => ⟨_,ins x,fix x⟩) per
  classical
  let D := fun y => if y ∈ U then Function.invFunOn C S y else y
  have left (x) (hx : x ∈ S) : D (C x) = x := by
    rw [show D (C x) = Function.invFunOn C S (C x) from ite_eq_left (mem_image_of_mem _ hx)]
    exact inj.leftInvOn_invFunOn hx
  refine ⟨s,D,ps,?_,?_,?_,?_,fun x => by simpa only [fix x] using left _ (ins x)⟩
  · intro y
    by_cases hy : y ∈ U
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [← df,left x hx,left _ ((flat_shift x).mpr hx)]
    · simp [D,hy,show y+((2*π,0):Plane) ∉ U from mt (per y).mp hy]
  · intro y hy
    obtain ⟨m,a⟩ := loc y (sub hy)
    exact a.congr (Eventually.mono m fun z hz => (ite_eq_left hz : D z = _).symm)
  · intro y hy
    obtain ⟨x,hx,e⟩ := sub hy
    rwa [← e,left x hx]
  · intro y hy
    obtain ⟨x,hx,e⟩ := sub hy
    rw [← e,left x hx]

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
