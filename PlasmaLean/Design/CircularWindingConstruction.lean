/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindingBand
public import PlasmaLean.Design.CircularWindingCollar
public import PlasmaLean.Design.CircularStressConstruction
public import PlasmaLean.Design.CircularStressStack

/-! # Separated windings with nonzero current on the circular construction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData
open scoped RealInnerProductSpace

def CurrentBranch (p : Poly) (R z : ℝ → ℝ → ℝ) (ι γ : ℝ) :=
  ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
    ∃ x ∈ CoilControl.retained γ 3, Irrational x ∧
      u^2 < |x-ι| ∧ |x-ι| < 2*u^2 ∧ 0 < ι*(x-ι) ∧
      ∃ b : ℝ, 0 < ι*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
        ∃ a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) (u^3) x r b,
          a.HasCollar ∧ ∀ L v : ℝ,
            (∫ s in (0:ℝ)..2*π, ⟪L • a.X (s,v), fderiv ℝ (torusMap R z) (s,v) (1,0)⟫)
              = L*(2*π*b)

theorem IrrationalTorus.current_branch {p : Poly} {R z : ℝ → ℝ → ℝ} {ι γ : ℝ}
    (i : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (h : 0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) :
    CurrentBranch p R z ι γ := by
  obtain ⟨s⟩ := i.immersed ak
  obtain ⟨r,pr,D,F,⟨P⟩,good⟩ := s.windings h.1 h.2.1 h.2.2
  obtain ⟨c,C,pc,pC,band⟩ := P.separated h.1 h.2.1 h.2.2
  refine ⟨r,c,C,pr,pc,pC,?_⟩
  filter_upwards [band,CoilControl.PeriodFamily.cube_lim.eventually good] with u pick all
  obtain ⟨x,hx,lo,hi,sg,bg,bl,bh⟩ := pick
  obtain ⟨A⟩ := all x hx
  have ret := hx.1
  rw [mul_div_cancel_left₀ γ two_ne_zero] at ret
  exact ⟨x,ret,CoilControl.retained_irrational h.1 ret,lo,hi,sg,_,bg,bl,bh,A,
    A.collar ak i.2.2.2.2.1,A.period⟩

theorem current_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      CurrentBranch p R z ι γ ∧ CurrentBranch p S w κ η := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',_⟩ :=
    sheet_construction ε he small
  exact ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    i.current_branch ar in1,o.current_branch as' in2⟩

end PlasmaLean.Circular.Construction.Flow
