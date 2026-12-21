/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyImmersion

/-! # Vacuum germs along both selected pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

def LocalTrace (K B : Map3) (t x r : ℝ) :=
  ∃ a : AnalyticTrace K B t x r, ∀ y, Cauchy.Extends K a.X y

def LocalDrops (p : Poly) (R z S w : ℝ → ℝ → ℝ) (ι κ γ η : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ s : ℝ, 0 < s ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T,
      (∃ x ∈ CoilControl.patch ι (2*γ) 1, Irrational x ∧
        LocalTrace (torusMap R z) (target p ∘ torusMap R z) t x r) ∧
      (∃ y ∈ CoilControl.patch κ (2*η) 1, Irrational y ∧
        LocalTrace (torusMap S w) (target p ∘ torusMap S w) t y s)

theorem local_vacuum_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      LocalDrops p R z S w ι κ γ η := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    r,pr,s,ps,T,mt,pt,ht,go⟩ := analytic_interface_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    r,pr,s,ps,T,mt,pt,ht,?_⟩
  intro t h
  obtain ⟨⟨x,mx,ix,⟨A⟩⟩,⟨y,my,iy,⟨B⟩⟩⟩ := go t h
  exact ⟨⟨x,mx,ix,A,Cauchy.trace_extension A ar i.2.2.2.2.1.immersion⟩,
    ⟨y,my,iy,B,Cauchy.trace_extension B as' o.2.2.2.2.1.immersion⟩⟩

end PlasmaLean.Circular.Construction.Flow
