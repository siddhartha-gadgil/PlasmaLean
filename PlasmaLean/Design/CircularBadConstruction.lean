/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpConstruction

/-! # Separated weak equilibria with zero meridional circulation in all three volumes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem zero_stack_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      ∀ μ P Q M : ℝ, 0 < μ → Q < P →
      ∃ (L δ t y r : ℝ) (W : Space → Space),
        0 < L ∧ M < L ∧ 0 < δ ∧ 0 < t ∧ L^2*t = μ*(P-Q) ∧ Irrational y ∧ 0 < r ∧
        let K := torusMap S w
        let U := thickening δ (range K)
        Sheet p S w W δ L μ P Q ∧ ZeroPeriod K (L • target p) ∧ ZeroPeriod K (L • W) ∧
        (∃ tr : WindingTrace K (target p ∘ K) t y r 0, ∀ v, W (K v) = tr.X v) ∧
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
          FieldTorus (L • W) A c x ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
          ZeroPeriod (torusMap A c) (L • W) ∧
          ZeroStacks S w A c U (L • target p) W L μ P Q x := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,_,_,_,_,
    _,_,_,δ,_,_,_,_,_,_,_,_,F,d,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ :=
    drop_return_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,?_⟩
  intro μ P Q M pm pq
  obtain ⟨L,pl,ml,u,t,pu,lt,_,scale,_,_,_,_,y,_,_,_,_,_,_,iy,_,_,_,_,_,_,_,r,_,_,pr,_,_,tr⟩ :=
    out μ P ((P+Q)/2) Q 1 M pm (by linarith) (by linarith) one_pos
  obtain ⟨_,b',_,W,_,pd,_,bw,_,sw,_,_,_,_,_,_,_,fam,_,_,zero,zw,_⟩ := tr
  refine ⟨L,δ,t,y,r,W,pl,ml,pd,(by positivity : 0 < u^3).trans lt,scale,iy,pr,
    sw,zero,zw,⟨b',bw⟩,?_⟩
  obtain ⟨_,_,fr⟩ := fam
  let f := fun x : ℝ => (d.k:ℝ)-x/(2*π)
  have tend : Tendsto f (𝓝 (Persist.offset d y)) (𝓝 y) := by
    have eq : f (Persist.offset d y) = y := by
      unfold f Persist.offset
      rw [mul_div_cancel_left₀ _ two_pi_pos.ne',sub_sub_cancel]
    simpa only [eq] using (show Continuous f by unfold f; fun_prop).tendsto (Persist.offset d y)
  intro bad
  obtain ⟨ω,hω,n⟩ := (fr.and_eventually (tend.eventually bad)).exists
  obtain ⟨ne,_,irr,Z,sh,tor,out,mer,_,_,get,_⟩ := hω
  apply n
  refine ⟨?_,irr,sweepR W Z ω d.k,sweepZ W Z ω d.k,sh.1,out,tor.2.1 L pl,
    tor.2.2.2.2.2.1,fun φ => ?_,get rfl⟩
  · intro e
    apply ne
    rw [← e]
    unfold Persist.offset f
    rw [sub_sub_cancel,mul_div_cancel₀ _ two_pi_pos.ne']
  · exact (mer φ).trans (by rw [mul_zero,mul_zero])

end PlasmaLean.Circular.Construction.Flow
