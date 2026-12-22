/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockRay

/-! # An analytic exterior magnetic torus in every vacuum neighborhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist PhaseData CoilControl

theorem clock_exterior {V : Set Space} (i : ClockFace) (pos : ∀ a t, 0 < i.R a t)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (co : IsCompact (closure (core i.R i.z)))
    {γ : ℝ} (pg : 0 < γ) (freq : i.ω ∈ retained γ 3) :
    ∃ k : ℝ, |k| = 1 ∧ ∀ τ : ℝ, 0 < τ → ∃ β Y, ClockLaunch i V k τ β Y ∧
      ∀ j : ℤ, SweptTorus V i.Y (i.sectionChart ∘ Y) (2*π*β) j ∧
        Disjoint (sweepRange i.Y (i.sectionChart ∘ Y) (2*π*β) j) (closure (core i.R i.z)) := by
  obtain ⟨x,k,unit,above⟩ := i.section_above
  obtain ⟨d,pd,go⟩ := clock_launch_sweep i pos vac
  refine ⟨k,unit,?_⟩
  intro τ pt
  obtain ⟨δ,pδ,lt⟩ := exists_between (lt_min pt pd)
  obtain ⟨β,Y,y⟩ := clock_launch i pos vac sub pg freq unit δ pδ
  obtain ⟨pz,dis,tor⟩ := go (lt_min_iff.mp lt).2 y
  obtain ⟨ib,ret,near,ay,deg,low,cl,⟨m,pm,side⟩,travel⟩ := y
  have le := (lt_min_iff.mp lt).1
  refine ⟨β,Y,⟨ib,ret,near.trans le,ay,deg,low,fun t =>
    ⟨(cl t).1.trans le.le,(cl t).2.trans le.le⟩,⟨m,pm,side⟩,travel⟩,fun j => ⟨tor j,?_⟩⟩
  let Z := i.sectionChart ∘ Y
  have tr (t) : Travels V i.Y (2*π) (Z t) := (travel t).1
  have apart := i.clock_apart pos vac sub tr pz dis β j
  obtain ⟨t,ht⟩ := degree_one two_pi_pos ay.continuous.fst
    (fun u => congrArg Prod.fst (deg u)) x
  have big (u) : i.z u 0 < (Z t).2 := by
    have a := above _ (pm.trans_le (side t)) u
    change (Y t).1 = x at ht
    rw [← ht] at a
    simpa [Z,ClockFace.sectionCurve,ClockFace.sectionPath] using a
  let U := Persist.suspend (track i.Y) Z (2*π*β/(2*π))
  let K := torusMap (fun x t => 1+(U (j*t-x) t).1) (fun x t => (U (j*t-x) t).2)
  have ck : Continuous K := (tor j).2.2.2.2.2.1.continuous
  have path : IsPathConnected (range K) := by
    rw [← image_univ]
    exact isPathConnected_univ.image ck
  have hit : K (-t,0) = point (0,Z t) := by
    have e := swept_zero (Z := Z) vac tr (2*π*β) j (-t)
    rw [neg_neg] at e
    exact e
  exact outside_core i.emb.periodicTorus.isCompact_range_torusMap.isClosed path apart
    ⟨(-t,0),hit⟩ (clock_ray i pos co (pz t) big)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
