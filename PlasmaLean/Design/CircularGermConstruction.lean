/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermPair
public import PlasmaLean.Design.CircularConfinedConstruction

/-! # A common circular field with two Diophantine interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

theorem diophantine_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      (AnalyticOnNhd ℝ (torusMap R z) univ → AnalyticOnNhd ℝ (torusMap S w) univ →
        JointDrops p R z S w ι κ γ η) := by
  obtain ⟨θ,_,_,_,τ,_,_,_,_,hm,_,_,_,sel⟩ := separated_torus_construction
  obtain ⟨_,_,hh,hp,vac,_,⟨_,_,_,_,D,h,conf⟩,⟨F⟩,all⟩ := sel 0
  have nz : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have rot := (all F).2.1
  obtain ⟨S,w,κ,η,o,os,pe,le,outside,do'⟩ := F.small_diophantine_torus hh hp nz rot he
  obtain ⟨b,bp,bm⟩ := attained_radius o os
  obtain ⟨R,z,ι,γ,i,is',pg,lg,inside,di⟩ := F.small_diophantine_torus hh hp nz rot (half_pos bp)
  obtain ⟨a,ap,am⟩ := attained_radius i is'
  have time := D.time_horizon hh hp conf
  exact ⟨_,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair_c1 hh i o,
    fun _ hl => nested_cores hh i o ap am bm (fun x => (is' x).2) (fun x => (os x).2) small hl,
    D.width_pair hh hp time ap,⟨pg,lg,inside⟩,⟨pe,le,outside⟩,
    fun x y => joint_drops (di x) (do' y)⟩

end PlasmaLean.Circular.Construction.Flow
