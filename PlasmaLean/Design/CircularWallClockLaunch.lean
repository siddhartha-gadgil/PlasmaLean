/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockLift
public import PlasmaLean.Design.CircularWallSectionEmbedding

/-! # Two families of invariant curves in the physical section -/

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

def ClockLaunch (i : ClockFace) (V : Set Space) (k τ β : ℝ) (Y : ℝ → Plane) :=
  Irrational β ∧ (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧ |β-i.ω| < τ ∧ AnalyticOnNhd ℝ Y univ ∧
  (∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) ∧
  (∀ t, 1/8 ≤ deriv (fun u => (Y u).1) t) ∧
  (∀ t, dist (Y t) (t,0) ≤ τ ∧ dist (deriv Y t) (1,0) ≤ τ) ∧
  (∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ k*(Y t).2) ∧
  ∀ t, Travels V i.Y (2*π) (i.sectionChart (Y t)) ∧
    back i.Y (2*π) (i.sectionChart (Y t)) = i.sectionChart (Y (t+2*π*β))

theorem clock_launch {V : Set Space} (i : ClockFace) (pos : ∀ a t, 0 < i.R a t)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    {γ : ℝ} (pg : 0 < γ) (freq : i.ω ∈ retained γ 3)
    {k : ℝ} (unit : |k| = 1) (τ : ℝ) (pt : 0 < τ) :
    ∃ β Y, ClockLaunch i V k τ β Y := by
  obtain ⟨G,r,pr,ag,dg,rot,a,p,per,law,travel⟩ :=
    clock_lift i pos vac sub (abs_pos.mp (by rw [unit]; exact one_pos))
  let δ := min τ (r/2)
  have cap : δ ≤ τ := min_le_left _ _
  have small : δ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self pr)
  obtain ⟨β,m,Z,ib,ret,near,pm,hi,az,dz,slope,inv,cl⟩ :=
    weighted_accumulation pr ag dg rot a p per law pg freq δ (by unfold δ; positivity)
  have mem (t : ℝ) : Z t ∈ flatBand r := by
    have bd := (cl t).1
    rw [Prod.dist_eq,max_le_iff] at bd
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using bd.2 : |(Z t).2-0| ≤ δ) small
  let Y := flipRadial k ∘ Z
  refine ⟨β,Y,ib,ret,near.trans_le cap,?_,?_,slope,?_,⟨m,pm,?_⟩,?_⟩
  · intro t _
    have h := az t (mem_univ t)
    exact (analyticAt_fst.comp h).prod (analyticAt_const.mul (analyticAt_snd.comp h))
  · intro t
    simp [Y,flipRadial,dz,Prod.mk_add_mk]
  · intro t
    have h := (az t (mem_univ t)).differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (fun t => (Z t).2) (deriv Z t).2 t := h.snd
    have h₁ : HasDerivAt (fun t => (Z t).1) (deriv Z t).1 t := h.fst
    have dy : HasDerivAt Y (flipRadial k (deriv Z t)) t := h₁.prodMk (h₂.const_mul k)
    rw [dy.deriv]
    simpa [Y,flipRadial,Prod.dist_eq,Real.dist_eq,abs_mul,unit] using
      And.intro ((cl t).1.trans cap) ((cl t).2.trans cap)
  · intro t
    change m ≤ k*(k*(Z t).2)
    rw [← mul_assoc,← sq,← sq_abs,unit,one_pow,one_mul]
    exact hi t
  · intro t
    obtain ⟨tr,eq⟩ := travel _ (mem t)
    exact ⟨tr,eq.symm.trans (congrArg (i.sectionChart ∘ flipRadial k) (inv t))⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
