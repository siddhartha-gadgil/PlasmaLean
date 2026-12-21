/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledTrace
public import PlasmaLean.Design.CircularScaledNormalized
public import PlasmaLean.Design.CircularScaledDeviation
public import PlasmaLean.Design.CircularUniformWinding

/-! # A common vacuum collar for the actual separated winding branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric CoilControl

def UniformBranch (K : Map3) (B : Space → Space) (ω γ : ℝ) :=
  ∃ r c C δ D : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < D ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ x ∈ retained γ 3, u^2 < |x-ω| ∧ |x-ω| < 2*u^2 ∧
      0 < ω*(x-ω) ∧ ∃ b : ℝ, 0 < ω*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
      ∃ (a : WindingTrace K (B ∘ K) (u^3) x r b) (V : Space → Space),
        VacuumField (thickening δ (range K)) V ∧ (∀ y, V (K y) = a.X y) ∧
        ∀ p ∈ thickening δ (range K), ‖V p - B p‖ ≤ u^2*D ∧
          ‖fderiv ℝ V p - fderiv ℝ B p‖ ≤ u^2*D

theorem uniform_branch {R z : ℝ → ℝ → ℝ} {ω γ : ℝ} {B : Space → Space} {U : Set Space}
    (emb : EmbeddedTorus R z) (vac : VacuumField U B) (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) ω)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    UniformBranch (torusMap R z) B ω γ := by
  obtain ⟨W,eq,σ,pσ,an,r,s,L,D,c,C,pr,ps,pD,pc,pC,good⟩ := seed.controlled_band pg lg ha
  obtain ⟨ε,pε,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  let I := ↥(Ioo (0:ℝ) ε)
  let e (i : I) := (i.val)^2
  have pe (i : I) : 0 < e i := sq_pos_of_pos i.property.1
  have get (i : I) := (all i.property).2
  choose x mx cap lo hi sg b bg bl bh A ctrl using get
  obtain ⟨Z,bound,sl⟩ := PotentialControl.uniform ctrl an pσ ps pD pe
    (fun i => (all i.property).1) cap
  rw [eq] at sl
  obtain ⟨δ,N,pδ,pN,V,v,val,bd⟩ := Cauchy.uniform_winding emb vac sub seed A e
    (fun i => (pe i).ne') (uniform_trace_gradient seed A e bound sl)
  refine ⟨r,c,C,δ,N,pr,pc,pC,pδ,pN,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε from pε)] with u hu
  let i : I := ⟨u,hu⟩
  refine ⟨x i,mx i,lo i,hi i,sg i,b i,bg i,bl i,bh i,A i,V i,v i,fun y => val y i,?_⟩
  intro p hp
  simpa only [abs_of_pos (pe i)] using bd p hp i

end PlasmaLean.Circular.Construction.Flow
