/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRadius
public import PlasmaLean.Design.CircularMovingActual
public import PlasmaLean.Design.CircularMovingStripMetric

/-! # Physical torus families and the remaining analytic comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

theorem pinned_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g d' r₀ : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧ 0 < d' ∧ 0 < r₀ ∧
        ∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ) (ρ : ℝ),
        0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Persist.Stable (target p) (2*π) (thickening (min δ ε') (range (torusMap S w)))
          (cthickening ρ (range d.Z)) ∧
        ∃ (f : ℝ → ℝ) (r σ c : ℝ), Continuous f ∧ AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (2*π) ∧
        range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
        band f r ⊆ Persist.strip d ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
        ∀ μ P Q H τ M C j ε₀ : ℝ, 0 < μ → Q < P → H < Q → 0 < τ → 0 < j → 0 < ε₀ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          LipschitzBranch d f r σ c (thickening δ (range (torusMap S w))) (u^2*N) ∧
          LipschitzBranch d f r σ c (thickening ε' (range (torusMap S w))) (t*E) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            |x-κ| < 1/4 ∧ |y-κ| < 1/4 ∧
            Persist.offset d x / (2*π) ∈ CoilControl.retained η 3 ∧
            Persist.offset d y / (2*π) ∈ CoilControl.retained η 3 ∧
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              DropTraces d L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g ∧
              let T := torusMap S w
              let U := thickening δ (range T)
              ∃ (a₁ : WindingTrace T (target p ∘ T) (u^3) x r₀ β)
                (a₂ : WindingTrace T (target p ∘ T) t y d' 0) (V W : Space → Space),
                (∀ q, V (T q) = a₁.X q) ∧ (∀ q, W (T q) = a₂.X q) ∧
                Sheet p S w V δ L μ P Q ∧ Sheet p S w W ε' L μ P H ∧
                VacuumField U V ∧
                (∀ q ∈ U, ‖V q - target p q‖ ≤ u^2*N ∧
                  ‖fderiv ℝ V q - fderiv ℝ (target p) q‖ ≤ u^2*N) ∧
                (∀ q (l : ℝ), g*u^2 ≤ ‖V (T q) - l • target p (T q)‖ ∧
                  g*u^2 ≤ ‖V (T q) - l • W (T q)‖) ∧
                ZeroPeriod T (L • target p) ∧ (∀ φ, meridional T (L • V) φ = L*(2*π*β)) ∧
                0 < t-u^3 ∧ L^2*(t-u^3) = μ*(Q-H) ∧
                √(t-u^3) < ε₀ ∧
                ∀ γ' : ℝ, 0 < γ' → γ' ≤ η → ∃ (J : ℝ ≃o ℝ) (b₁ D₁ δ₁ : ℝ) (Y : ℝ → ℂ → Angles),
                  0 < b₁ ∧ 0 < D₁ ∧ 0 < δ₁ ∧
                  PinnedStrip (lifted d (back V (2*π))) J f (Persist.offset d x) γ' r b₁ D₁ δ₁ Y ∧
                  let A := stripSurface d V Y
                  ∃ s : ℝ, s ≠ 0 ∧
                  range (A x) = range T ∧
                  (∃ (a' : WindingTrace T (target p ∘ T) (u^3) x r₀ β) (Z : Label),
                    (∀ q, V (T q) = a'.X q) ∧ AnalyticOnNhd ℝ Z univ ∧
                    (∀ q : Plane, a'.A (Z q,q.2) = q.1) ∧ A x = T ∘ relabel Z) ∧
                  (∀ᶠ l in 𝓝 x, l ∈ retained γ' 3 → Nonempty (MarkedSeed (A l) (V ∘ A l) l β)) ∧
                  (∀ ξ : ℝ, 0 < ξ → ∀ᶠ l in 𝓝 x, l ∈ retained γ' 3 → 0 < s*(l-x) →
                    C1Move (A x) (A l) ξ ∧ Disjoint (range (A l)) (closure (core S w))) ∧
                  (MetricWindow A V η γ' (t-u^3) x y β d' C j u →
                    CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    drop_return_radius ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,?_⟩
  intro μ P Q H τ M C j ε₀ pm pq qh pt pj pe
  obtain ⟨M',large⟩ := eventually_atTop.1 (moving_large (C := C) pm pq qh pj pe)
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad ins
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr⟩ := out μ P Q H τ (max M M') pm pq qh pt
  obtain ⟨ml,ml'⟩ := max_lt_iff.mp ml
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr,?_⟩
  obtain ⟨a₁,a₂,V,W,_,_,val,bw,sv,sw,norm,vv,bv,_,_,dist,_,_,_,_,zero,_⟩ := tr
  have scale : L^2*(t-u^3) = μ*(Q-H) := by linarith
  refine ⟨a₁,a₂,V,W,val,bw,sv,sw,vv,bv,dist,zero,?_,sub_pos.mpr lt,scale,?_⟩
  · intro φ
    unfold meridional
    simp_rw [Pi.smul_apply,val]
    exact a₁.period L φ
  obtain ⟨pD,tiny,_,_,widthD,sm,gap⟩ := large L ml'.le u t x y pu e h xy yx
  refine ⟨tiny,?_⟩
  intro γ' pos le
  have cov := self_subset_thickening pδ (range (torusMap S w))
  obtain ⟨J,_,_,_,br,pinned⟩ := moving_strip_branch d o sg ex (cores 1 one_pos).outer inside as' af pf rad eq
    ins pc v.1 ix pr' in2.1 in2.2.1 fx a₁ cov val vv bv
  obtain ⟨a',Z,same,az,right,left,align⟩ := br.aligned inside o as' a₁ pr' vv cov val
    (retained_irrational in2.1 fx)
  obtain ⟨b₁,D₁,δ₁,pb₁,pD₁,pδ₁,Y,pin⟩ := pinned γ' pos le
  obtain ⟨ax,mark,mov,phys⟩ := pin.physical
  have side : -(sgn*σ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (by intro e'; simp [e'] at st) (by intro e'; simp [e'] at sg))
  refine ⟨J,b₁,D₁,δ₁,Y,pb₁,pD₁,pδ₁,pin.1,_,side,?_,⟨a',Z,by rw [same]; exact val,az,right,ax.trans align⟩,mark,mov,?_⟩
  · rw [ax]
    exact br.2.2.2.2.2.1
  rintro ⟨δ',N',m,M'',T,bd,pδ',cap,rr,pm',pM',fit,pair'⟩
  have ma : x ∈ threeWindow γ' δ' x := by
    refine ⟨?_,by simp [pδ'.le]⟩
    intro n hn k
    exact (div_le_div_of_nonneg_right le (by positivity)).trans (mx n hn k)
  have central := fit x ma
  rw [ax,align] at central
  have geo : QuadraticGeometry S w (thickening δ (range (torusMap S w))) V η (t-u^3) x y β d' Z :=
    ⟨γ',δ',_,C,j,N',m,M'',_,T,gap,pos,bd,pδ',rr,central,pD,sm,by linarith,pm',pM',pair',
      side,phys T (Eventually.of_forall fun l hl _ => fit l hl)⟩
  have val' : ∀ q, V (torusMap S w q) = a'.X q := by rw [same]; exact val
  have ret := geo.prepare in2.1 mx my as' o.2.2.2.2.1 a' a₂ val' az right left
  have data := ret.prepare in2.1 mx my as' o.2.2.2.2.1 a' a₂ val' az right left
  apply data.solve in2.1 mx my sv.1 sv.2.1 (Stress.field_tangent o L) _ pm (fun q => (norm q).1) scale
  intro q
  obtain ⟨v',w'',_,tan,_⟩ := a₁.flow q
  exact ⟨L • (v',w''),by rw [map_smul,tan,Pi.smul_apply,val]⟩

end PlasmaLean.Circular.Construction.Flow
