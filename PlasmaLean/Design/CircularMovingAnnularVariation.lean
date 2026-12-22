/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAnnularGeometry

/-! # Variations of the magnetic field on an open annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData


variable (j i : CurvedFace)

open CoilControl

theorem annular_variations (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {K : Map3} (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ q, Function.Injective (fderiv ℝ K q))
    (ran : range i.toTestFace.map = range K)
    {V : Set Space} (op : IsOpen V) (sub : j.annulus i ⊆ V) (inc : range K ⊆ V) :
    ∃ U ⊆ V, IsOpen U ∧ IsPreconnected U ∧ j.annulus i ⊆ U ∧
      U ∩ frontier (j.annulus i) = range K ∧
      (∀ p, j.toTestFace.map p ∈ closure (j.annulus i)) ∧
      ∀ D : Space → Space, VacuumField (j.annulus i) D →
        ContDiffOn ℝ 2 D V → ContinuousOn D (closure (j.annulus i)) →
          AnnularVariation (j.annulus i) U K D := by
  obtain ⟨U,uv,ou,conn,su,face⟩ := j.annular_geometry i oj oi nest op sub (ran ▸ inc)
  rw [ran] at face
  refine ⟨U,uv,ou,conn,su,face,fun p => j.annulus_inner i oj nest (mem_range_self p),?_⟩
  intro D vac smooth cont
  exact ⟨su,ou,conn,face,fun p => (ak p trivial).differentiableAt,imm,smooth.mono uv,vac,cont⟩

theorem annular_marked (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {K G : Map3} {ν β : ℝ} (a : MarkedSeed K G ν β)
    (ran : range i.toTestFace.map = range K)
    {V : Set Space} (op : IsOpen V) (sub : closure (j.annulus i) ⊆ V) :
    ∃ U ⊆ V, (range j.toTestFace.map ⊆ closure (j.annulus i)) ∧
      ∀ D : Space → Space, VacuumField (j.annulus i) D → ContDiffOn ℝ 2 D V →
        AnnularVariation (j.annulus i) U K D := by
  have inc : range K ⊆ V := by
    rw [← ran]
    apply Subset.trans _ sub
    rw [j.closure_annulus i oj nest,i.closure_core_eq oi]
    exact fun _ hx => ⟨Or.inr hx,fun m =>
      disjoint_left.mp i.core_off (nest (subset_closure m)) hx⟩
  obtain ⟨U,uv,_,_,_,_,_,get⟩ :=
    j.annular_variations i oj oi nest a.ak a.imm ran op (subset_closure.trans sub) inc
  exact ⟨U,uv,j.annulus_inner i oj nest,fun D vac sm => get D vac sm (sm.continuousOn.mono sub)⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
