/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidArcs

/-! # Twist charts and pressure selection for the same two interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

theorem section_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      ∃ F : Flow p (2*π), ∃ d : SectionWitness F R z ι, ∃ e : SectionWitness F S w κ,
      (∀ x, d.Z x ∈ F.LaunchDomain) ∧ (∀ x, e.Z x ∈ F.LaunchDomain) ∧
      (F.FlowAnalytic → d.Competitor → e.Competitor →
        JointDrops p R z S w ι κ γ η) := by
  obtain ⟨θ,ht,_,_,A,B,τ,hA,hB,ha,hb,hd,hm,_,_,_,sel⟩ := stable_quadratic_construction
  obtain ⟨_,_,hh,hp,vac,⟨f,limits,_⟩,⟨F⟩,all⟩ := sel 0
  have nz : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hm)
  obtain ⟨S,w,κ,η,o,os,pe,le,outside,e,es⟩ := (all F).1.small_section hh hp hA hB ha hb hd nz he F.launch_domain
  obtain ⟨b,bp,bm⟩ := attained_radius o os
  obtain ⟨R,z,ι,γ,i,is',pg,lg,inside,d,ds⟩ := (all F).1.small_section hh hp hA hB ha hb hd nz (half_pos bp) F.launch_domain
  obtain ⟨a,ap,am⟩ := attained_radius i is'
  obtain ⟨D⟩ := f.phase_data hh hp ht
  obtain ⟨_,conf⟩ := D.confined hh hp (f.peak_band hh hp ht limits)
    (by simpa using f.energyAction_smooth hh hp ht 2)
  have time := D.time_horizon hh hp conf
  exact ⟨_,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair_c1 hh i o,
    fun _ hl => nested_cores hh i o ap am bm (fun x => (is' x).2) (fun x => (os x).2) small hl,
    D.width_pair hh hp time ap,⟨pg,lg,inside⟩,⟨pe,le,outside⟩,
    F,d,e,ds,es,fun flow x y => joint_drops
      (i.pressure_drops (d.upgrade ds flow x) pg lg inside)
      (o.pressure_drops (e.upgrade es flow y) pe le outside)⟩

end PlasmaLean.Circular.Construction.Flow
