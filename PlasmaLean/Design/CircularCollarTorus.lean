/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarBalls
public import PlasmaLean.Design.CircularCollarDescent

/-! # A vacuum field on a uniform neighbourhood of a compact embedded torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

def Collar (K X : Plane → Space) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ V : Space → Space, VacuumField (thickening δ (range K)) V ∧
    ∀ x, V (K x) = X x

theorem torus_collar {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (inj : InjectiveModPeriods R z) {X : Plane → Space}
    (xa : ∀ a u, X (a+2*π,u) = X (a,u)) (xu : ∀ a u, X (a,u+2*π) = X (a,u))
    (loc : ∀ x, Extends (torusMap R z) X x) : Collar (torusMap R z) X := by
  let K := torusMap R z
  have cover (x) : ∃ (r : ℝ) (B : Space → Space), 0 < r ∧ VacuumField (ball (K x) r) B ∧
      ∀ y, K y ∈ ball (K x) r → B (K y) = X y := by
    obtain ⟨Ω,B,m,v,eq⟩ := loc x
    obtain ⟨s,ps,sub⟩ := Metric.isOpen_iff.mp v.isOpen _ m
    obtain ⟨t,pt,val⟩ := descent emb inj xa xu eq
    exact ⟨min s t,B,lt_min ps pt,v.mono isOpen_ball ((ball_subset_ball (min_le_left s t)).trans sub),
      fun y hy => val y (ball_subset_ball (min_le_right s t) hy)⟩
  choose r B pr v val using cover
  have ds : Differentiable ℝ K := emb.contDiff_torusMap.differentiable (by norm_num)
  have half (x) := (v x).mono isOpen_ball (ball_subset_ball (half_le_self (pr x).le))
  obtain ⟨V,vac,e⟩ := glue half (half_agree ds emb.immersion pr v val)
  have sub : range K ⊆ ⋃ x, ball (K x) (r x/2) := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (pr x))⟩
  obtain ⟨δ,pd,hδ⟩ := emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    vac.isOpen sub
  exact ⟨δ,pd,V,vac.mono isOpen_thickening hδ,fun x =>
    (e x (mem_ball_self (half_pos (pr x)))).trans (val x x (mem_ball_self (pr x)))⟩

end Cauchy

end PlasmaLean.Circular.Construction.Flow
