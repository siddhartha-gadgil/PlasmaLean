/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpAngleDrop

/-! # Opposing sheet currents and independent traces at both pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem angled_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ μ P Q M τ : ℝ, 0 < μ → Q < P → 0 < τ →
      ∃ (L δ t y r β g : ℝ) (W : Space → Space),
        0 < L ∧ M < L ∧ 0 < δ ∧ 0 < t ∧ L^2*t = μ*(P-Q) ∧ Irrational y ∧ 0 < r ∧
        0 < g ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        let K := torusMap S w
        let U := thickening δ (range K)
        Sheet p S w W δ L μ P Q ∧ ZeroPeriod K (L • target p) ∧ (∀ φ, meridional K (L • W) φ = L*(2*π*β)) ∧
        (∀ q (l : ℝ), g ≤ ‖W (K q) - l • target p (K q)‖) ∧
        (∃ tr : WindingTrace K (target p ∘ K) t y r β, ∀ v, W (K v) = tr.X v) ∧
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
          FieldTorus (L • W) A c x ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
          (∀ φ, meridional (torusMap A c) (L • W) φ = L*(2*π*β)) ∧
          Nonempty (MarkedSeed (torusMap A c) (W ∘ torusMap A c) x β) ∧
          ∀ ξ : ℝ, 0 < ξ → ∃ v Δ : ℝ, Irrational v ∧
            (∃ γ : ℝ, 0 < γ ∧ v ∈ CoilControl.retained γ 3) ∧ v ≠ x ∧ 0 < Δ ∧
            ∀ H : ℝ, H ≤ Q → Q-H < Δ →
            ∃ j : ℝ, |j-β| < ξ ∧ β*(j-β) < 0 ∧ 0 < β*j ∧
              AngledStack S w A c U (L • target p) W L μ P Q H v j := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,_,_,_,ak,
    _,δ,_,_,_,g,_,_,_,_,_,pg,F,d,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ :=
    drop_return_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,?_⟩
  intro μ P Q M τ pm pq pt
  obtain ⟨L,pl,ml,u,t,pu,_,scale,_,_,_,y,_,_,_,_,_,_,_,iy,_,_,_,_,_,_,_,r,_,β,pr,_,pb,cur,tr⟩ :=
    out μ P Q (Q-1) τ M pm pq (by linarith) pt
  obtain ⟨b',_,W,_,pd,_,bw,_,sw,_,ji,_,_,_,_,sep,fam,_,_,_,zero,_,mer⟩ := tr
  have nz : β ≠ 0 := right_ne_zero_of_mul pb.ne'
  refine ⟨L,δ,u^3,y,r,β,g*u^2,W,pl,ml,pd,by positivity,scale,iy,pr,by positivity,pb,cur,
    sw,zero,fun φ => ?_,fun q l => (sep q l).1,⟨b',bw⟩,?_⟩
  · have e := (mer φ).1
    rw [show meridional (torusMap S w) (L • target p) φ = 0 from zero φ,sub_zero] at e
    exact e
  obtain ⟨_,pγ,fr⟩ := fam
  let f := fun x : ℝ => (d.k:ℝ)-x/(2*π)
  have tend : Tendsto f (𝓝 (Persist.offset d y)) (𝓝 y) := by
    have eq : f (Persist.offset d y) = y := by
      unfold f Persist.offset
      rw [mul_div_cancel_left₀ _ two_pi_pos.ne',sub_sub_cancel]
    simpa only [eq] using (show Continuous f by unfold f; fun_prop).tendsto (Persist.offset d y)
  intro bad
  obtain ⟨ω,hω,n⟩ := (fr.and_eventually (tend.eventually bad)).exists
  obtain ⟨ne,fx,irr,Z,sh,tor,out,per,⟨seed⟩,_⟩ := hω
  apply n
  refine ⟨?_,irr,sweepR W Z ω d.k,sweepZ W Z ω d.k,sh.1,out,tor.2.1 L pl,
    tor.2.2.2.2.2.1,per,⟨seed⟩,?_⟩
  · intro e
    apply ne
    rw [← e]
    unfold Persist.offset f
    rw [sub_sub_cancel,mul_div_cancel₀ _ two_pi_pos.ne']
  apply angled_drop sh.2 sw.1 sw.2.1 (field_tangent o L) _
    (field_line_tangent (tor.2.1 L pl) tor.2.2.2.2.1) pm pl (fun q => (ji q).1) pγ fx seed nz
  intro q
  obtain ⟨v,l,_,e,_⟩ := b'.flow q
  exact ⟨L • (v,l),by rw [map_smul,Pi.smul_apply,bw,e]⟩

end PlasmaLean.Circular.Construction.Flow
