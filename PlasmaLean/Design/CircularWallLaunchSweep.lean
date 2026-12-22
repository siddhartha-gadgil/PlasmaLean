/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockLaunch
public import PlasmaLean.Design.CircularWallClockSweep

/-! # Embedded analytic tori from sufficiently small transverse launches -/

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

theorem clock_launch_sweep {V : Set Space} (i : ClockFace) (pos : ∀ a t, 0 < i.R a t)
    (vac : VacuumField V i.Y) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k τ β : ℝ} {Y : ℝ → Plane}, τ < d → ClockLaunch i V k τ β Y →
      let Z := i.sectionChart ∘ Y
      (∀ t, 0 < 1+(Z t).1) ∧ Disjoint (range Z) (range i.sectionCurve) ∧
      ∀ j : ℤ, SweptTorus V i.Y Z (2*π*β) j := by
  obtain ⟨r,pr,inj⟩ := i.section_embedding
  have pc : Function.Periodic (fun x => 0 < 1+(i.sectionChart x).1) ((2*π,0):Plane) := by
    intro x
    simp only [i.sectionChart_period x]
  have localPos (t : ℝ) : 0 < 1+(i.sectionChart (t,0)).1 := by
    rw [i.sectionChart_zero]
    simp only [ClockFace.sectionPath,zero_mul,add_zero]
    linarith [pos t 0]
  obtain ⟨s,ps,go⟩ := periodic_band pc (fun t =>
    (continuousAt_const.add (i.sectionChart_analytic (t,0) trivial).continuousAt.fst).eventually
      (lt_mem_nhds (localPos t)))
  refine ⟨min r s,lt_min pr ps,?_⟩
  intro k τ β Y small y Z
  obtain ⟨ib,_,_,ay,deg,low,cl,⟨m,pm,hi⟩,track⟩ := y
  have mem (x : ℝ) : Y x ∈ flatBand (min r s) := by
    have a := (cl x).1
    rw [Prod.dist_eq,max_le_iff] at a
    simpa [flatBand,band,Real.dist_eq] using a.2.trans_lt small
  have inside (x) := flat_mono (min_le_left r s) (mem x)
  have pz (x) : 0 < 1+(Z x).1 := go _ (flat_mono (min_le_right r s) (mem x))
  refine ⟨pz,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨t,e⟩
    obtain ⟨n,hn⟩ := inj _ (by simpa [flatBand,band] using pr : (t,0) ∈ flatBand r)
      _ (inside x) ((i.sectionChart_zero t).trans e)
    have h := hi x
    rw [hn] at h
    simp at h
    linarith
  intro j
  have az : AnalyticOnNhd ℝ Z univ := fun t _ =>
    (i.sectionChart_analytic _ trivial).comp (ay t trivial)
  have per : Function.Periodic Z (2*π) := fun x => by
    simp only [Z,Function.comp_apply,deg,i.sectionChart_period _]
  have mono : StrictMono (fun t => (Y t).1) :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (low t)
  have ip (x y : ℝ) (e : Z x = Z y) : ∃ n : ℤ, x = y + n • (2*π) := by
    obtain ⟨n,hn⟩ := inj _ (inside y) _ (inside x) e.symm
    have py : Function.Periodic (fun u => (Y u).1-u) (2*π) := by
      intro u
      simp [deg]
    have pn := py.zsmul n y
    refine ⟨n,mono.injective ?_⟩
    rw [hn]
    simp only [Prod.fst_add,Prod.smul_fst]
    linarith
  unfold SweptTorus
  rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
  exact clock_sweep_embedded vac az (fun x => (track x).1) (fun x => (track x).2) per pz ib ip j

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
