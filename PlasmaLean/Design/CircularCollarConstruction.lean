/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarEquality

/-! # Analytic vacuum fields on full neighbourhoods of both pressure surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

def CollarTrace (K B : Map3) (t x r : ℝ) :=
  ∃ a : AnalyticTrace K B t x r, ∃ δ : ℝ, 0 < δ ∧ ∃ V : Space → Space,
    VacuumField (Metric.thickening δ (range K)) V ∧
    AnalyticOnNhd ℝ V (Metric.thickening δ (range K)) ∧ (∀ y, V (K y) = a.X y) ∧
    ∀ W : Space → Space, VacuumField (Metric.thickening δ (range K)) W →
      (∀ y, W (K y) = a.X y) → EqOn V W (Metric.thickening δ (range K))

theorem LocalTrace.collar {R z : ℝ → ℝ → ℝ} {B : Map3} {t x r : ℝ}
    (l : LocalTrace (torusMap R z) B t x r) (emb : EmbeddedTorus R z)
    (inj : InjectiveModPeriods R z) : CollarTrace (torusMap R z) B t x r := by
  obtain ⟨a,loc⟩ := l
  obtain ⟨δ,pd,V,v,val⟩ := Cauchy.torus_collar emb inj a.xa a.xu loc
  exact ⟨a,δ,pd,V,v,CoilControl.vacuum_analytic v,val,fun W w e =>
    Cauchy.collar_unique (emb.contDiff_torusMap.differentiable (by norm_num))
      emb.immersion v w (fun y => (val y).trans (e y).symm) (Subset.refl _)⟩

def CollarDrops (p : Poly) (R z S w : ℝ → ℝ → ℝ) (ι κ γ η : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ s : ℝ, 0 < s ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T,
      (∃ x ∈ CoilControl.patch ι (2*γ) 1, Irrational x ∧
        CollarTrace (torusMap R z) (target p ∘ torusMap R z) t x r) ∧
      (∃ y ∈ CoilControl.patch κ (2*η) 1, Irrational y ∧
        CollarTrace (torusMap S w) (target p ∘ torusMap S w) t y s)

theorem vacuum_collar_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      CollarDrops p R z S w ι κ γ η := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    r,pr,s,ps,T,mt,pt,ht,go⟩ := local_vacuum_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    r,pr,s,ps,T,mt,pt,ht,?_⟩
  intro t h
  obtain ⟨⟨x,mx,ix,A⟩,⟨y,my,iy,B⟩⟩ := go t h
  exact ⟨⟨x,mx,ix,A.collar i.2.2.2.2.1 i.2.2.1⟩,
    ⟨y,my,iy,B.collar o.2.2.2.2.1 o.2.2.1⟩⟩

end PlasmaLean.Circular.Construction.Flow
