/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingInterior

public import PlasmaLean.Design.CircularJumpConstruction
public import PlasmaLean.Design.CircularMovingCenterTrace

/-! # A fixed lower bound on the total branch speed before scale selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress

namespace Stress

def CenteredTraces (P : Poly) (R z : ℝ → ℝ → ℝ) (L μ p q s t u x y r d β δ N h ε E g s₀ : ℝ) :=
  let K := torusMap R z
  let B := L • target P
  ∃ (a : WindingTrace K (target P ∘ K) t x r β) (b : WindingTrace K (target P ∘ K) u y d 0)
    (V W : Space → Space), InverseControl a.A s₀ ∧ 0 < δ ∧ 0 < ε ∧
    (∀ m, V (K m) = a.X m) ∧ (∀ m, W (K m) = b.X m) ∧
    Sheet P R z V δ L μ p q ∧ Sheet P R z W ε L μ p s ∧
    (∀ m, ‖(L • V) (K m)‖^2 = ‖B (K m)‖^2 + 2*μ*(p-q) ∧
      ‖(L • W) (K m)‖^2 = ‖(L • V) (K m)‖^2 + 2*μ*(q-s)) ∧
    VacuumField (Metric.thickening δ (range K)) V ∧
    (∀ m ∈ Metric.thickening δ (range K), ‖V m - target P m‖ ≤ h^2*N ∧
      ‖fderiv ℝ V m - fderiv ℝ (target P) m‖ ≤ h^2*N) ∧
    VacuumField (Metric.thickening ε (range K)) W ∧
    (∀ m ∈ Metric.thickening ε (range K), ‖W m - target P m‖ ≤ u*E ∧
      ‖fderiv ℝ W m - fderiv ℝ (target P) m‖ ≤ u*E) ∧
    (∀ z (l : ℝ), g*h^2 ≤ ‖V (K z) - l • target P (K z)‖ ∧
      g*h^2 ≤ ‖V (K z) - l • W (K z)‖) ∧
    ZeroPeriod K B ∧ ZeroPeriod K (L • W) ∧
    ∀ v, meridional K (L • V) v - meridional K B v = L*(2*π*β) ∧
      meridional K (L • W) v - meridional K (L • V) v = -(L*(2*π*β)) ∧
      meridional K (L • V) v - meridional K B v ≠ 0 ∧
      meridional K (L • W) v - meridional K (L • V) v ≠ 0


end Stress

private theorem section_trace_radius (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      (∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ), (∀ x, d.Z x ∈ F.LaunchDomain)) ∧
      ∃ K δ N ε' E g d' r₀ s₀ : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧ 0 < d' ∧ 0 < r₀ ∧ 0 < s₀ ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              CenteredTraces p S w L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g s₀ := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,F,d₁,d₂,ds,es,fl,_,_⟩ :=
    interior_flow_construction ε he small
  have ar := d₁.upgrade ds fl d₁.has_competitor
  have as' := d₂.upgrade es fl d₂.has_competitor
  obtain ⟨seed⟩ := o.immersed as'
  obtain ⟨s₀,ps₀,r,c,C,δ,N,pr,pc,_,pδ,pN,branch⟩ :=
    uniform_center_branch o.2.2.2.2.1 vac o.in_domain seed in2.1 in2.2.1 in2.2.2
  have irr := CoilControl.retained_irrational (by linarith [in2.1] : 0 < 2*η) in2.2.2
  obtain ⟨g,pg,ang⟩ := o.angle_control vac o.in_domain seed irr pc pN
  obtain ⟨d,K,ε',E,pd,pk,pε,pE,T,_,lim,total⟩ := uniform_total o.2.2.2.2.1 vac o.in_domain
    seed in2.1 in2.2.1 in2.2.2
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    ⟨F,d₂,es⟩,K,δ,N,ε',E,g/2,d,r,s₀,pk,pδ,pN,pε,pE,half_pos pg,pd,pr,ps₀,?_⟩
  intro μ P Q H τ M pm pq qh pt
  let k := (P-H)/(P-Q)
  have big : 1 < k := (one_lt_div (sub_pos.mpr pq)).mpr (by linarith)
  have sq : Tendsto (fun v : ℝ => v^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using pow_pos (show 0 < v from hv) _
  have short : ∀ᶠ v : ℝ in 𝓝[>] 0, k*v^2*E < g/4 :=
    (show Continuous (fun v : ℝ => k*v^2*E) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simp [pg] : k*0^2*E < g/4))
  obtain ⟨v,pv,⟨⟨⟨pick,test⟩,sh⟩,tiny,L,pl,ml,e,f,smallL⟩,ht⟩ := sixth_selection lim
    (zero_lt_one.trans big) ((((sq.eventually branch).and (sq.eventually ang)).and short).and
      (joint_scale (K := K) (C := C) (S := H) pm pq pt M))
  obtain ⟨x,mx,lo,hi,sg,β,bg,bl,bh,A,V,inv,vv,val,bd⟩ := pick
  have ix := CoilControl.retained_irrational in2.1 mx
  have nz : β ≠ 0 := right_ne_zero_of_mul (ne_of_gt bg)
  obtain ⟨y,my,drift,Y,W,ww,wb,wd⟩ := total _ ht
  have iy := CoilControl.retained_irrational in2.1 my
  have close := drift.trans tiny
  have lower : (v^2)^2/2 < |x-y| := by linarith [abs_sub_le x y κ]
  have upper : |x-y| < 3*(v^2)^2 := by
    rw [abs_sub_comm y κ] at close
    linarith [abs_sub_le x κ y,sq_nonneg (v^2)]
  have mid := (cores L pl).outer
  have gap := test A V pδ vv val bd bl
  have ne : L*(2*π*β) ≠ 0 := by positivity
  have zero : ZeroPeriod (torusMap S w) (L • target p) := seed_period o hh L
  have last : ZeroPeriod (torusMap S w) (L • W) := by
    intro u
    simp only [Pi.smul_apply,wb]
    simpa using Y.period L u
  refine ⟨L,pl,ml,v^2,k*(v^2)^3,by positivity,lt_mul_of_one_lt_left (by positivity) big,
    e,f,x,mx,y,my,ix,iy,lo,hi,sg,drift,lower,upper,β,bg,smallL β nz bh,
    A,Y,V,W,inv,pδ,pε,val,wb,winding_balance hh o mid A pδ vv val pm e,
    winding_balance hh o mid Y pε ww wb pm f,?_,vv,bd,ww,wd,?_,zero,last,?_⟩
  · intro m
    simp only [Pi.smul_apply,val,wb,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      A.jump,Y.jump,Function.comp_apply]
    constructor
    · linear_combination 2*e
    · linear_combination 2*f - 2*e
  · intro z l
    have le : ‖V (torusMap S w z)‖ ≤ ‖W (torusMap S w z)‖ := by
      rw [val,wb,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),A.jump,Y.jump]
      linarith [mul_lt_mul_of_pos_right big (by positivity : 0 < (v^2)^3)]
    have near := (wd _ (Metric.self_subset_thickening pε _ (mem_range_self z))).1
    refine ⟨le_trans ?_ (gap z l),?_⟩
    · exact mul_le_mul_of_nonneg_right (half_le_self pg.le) (sq_nonneg _)
    rw [div_mul_eq_mul_div]
    apply line_perturb (gap z) le _ l
    exact near.trans (by linarith [mul_lt_mul_of_pos_right sh (by positivity : 0 < (v^2)^2)])
  · intro u
    unfold meridional
    rw [zero u,last u]
    simp only [Pi.smul_apply,val,A.period]
    simp [ne]

open Metric

private theorem twisting_return_radius (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g d' r₀ s₀ : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧ 0 < d' ∧ 0 < r₀ ∧ 0 < s₀ ∧
        ∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ) (ρ : ℝ),
        0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Persist.Stable (target p) (2*π) (thickening (min δ ε') (range (torusMap S w)))
          (cthickening ρ (range d.Z)) ∧
        ∃ (U : Set Plane) (σ c : ℝ), IsOpen U ∧ range d.Z ⊆ d.chart.C '' U ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ U, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          Persist.BranchTwist d U σ c (thickening δ (range (torusMap S w))) (u^2*N) ∧
          Persist.BranchTwist d U σ c (thickening ε' (range (torusMap S w))) (t*E) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              CenteredTraces p S w L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g s₀ := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    ⟨F,d,inside⟩,K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,out⟩ :=
    section_trace_radius ε he small
  obtain ⟨ρ,pr,sub,stable⟩ := Persist.section_stable d o inside vac isOpen_thickening
    (self_subset_thickening (lt_min pδ pε) _)
  obtain ⟨U,σ,c,tol₀,op,cov,sg,pc,ptol,seed,tw⟩ :=
    Persist.uniform_twist d o inside vac isOpen_thickening
      (self_subset_thickening (lt_min pδ pε) _)
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,U,σ,c,op,cov,sg,pc,seed,?_⟩
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨M',enough⟩ := Persist.pressure_small ptol N E (μ*(P-Q)) (μ*(P-H))
  obtain ⟨L,pl,ml,u,t,pu,lt,e,f,rest⟩ := out μ P Q H τ (max M M') pm pq qh pt
  obtain ⟨m,n⟩ := max_lt_iff.mp ml
  obtain ⟨i₁,i₂⟩ := enough L u t n pu (lt_trans (by positivity) lt) e f
  exact ⟨L,pl,m,u,t,pu,lt,e,f,
    Persist.apply_twist d tw isOpen_thickening (thickening_mono (min_le_left _ _) _) i₁,
    Persist.apply_twist d tw isOpen_thickening (thickening_mono (min_le_right _ _) _) i₂,rest⟩

open Persist

theorem centered_return_radius (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g d' r₀ s₀ : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧ 0 < d' ∧ 0 < r₀ ∧ 0 < s₀ ∧
        ∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ) (ρ : ℝ),
        0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Persist.Stable (target p) (2*π) (thickening (min δ ε') (range (torusMap S w)))
          (cthickening ρ (range d.Z)) ∧
        ∃ (f : ℝ → ℝ) (r σ c : ℝ), Continuous f ∧ AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (2*π) ∧
        range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
        band f r ⊆ Persist.strip d ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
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
              CenteredTraces p S w L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g s₀ := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,U,σ,c,op,cov,sg,pc,seed,out⟩ :=
    twisting_return_radius ε he small
  have ins : U ⊆ Persist.strip d := by
    obtain ⟨L,_,_,u,t,_,_,_,_,tw,_,x,_,y,_,_,_,_,_,_,_,_,_,β,_,_,tr⟩ :=
      out 1 2 1 0 1 0 one_pos (by norm_num) one_pos one_pos
    obtain ⟨_,_,V,_,_,_,_,_,_,_,_,_,vv,bd,_⟩ := tr
    exact fun q hq => ((tw V vv bd).2 q hq).2.1
  obtain ⟨f,r,cf,pf,eq,rad,inc⟩ := annular_cover d op ins cov
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  have stripSub : band f r ⊆ Persist.strip d := by
    intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    simpa [Persist.strip] using ins hq
  have af := (profile d rad pf eq stripSub).1
  have upgrade {V : Set Space} {n : ℝ} (cover : range (torusMap S w) ⊆ V)
      (a : BranchTwist d U σ c V n) : PeriodBranch d f r σ c V n := by
    have ann := on_band d (band_open cf r) inc a
    have center := central_branch d inside o as' cf pf eq rad stripSub cover ann
    have mark := mark_branch d inside o as' pf eq rad stripSub cover center
    have meet := intersect_branch d af pf rad stripSub sg pc mark
    have flank := flanked_branch d af pf sg pc rad (persistent_branch d meet)
    have sweep := swept_branch d inside o as' cf pf eq rad stripSub cover flank
    exact period_branch d inside o as' af pf eq rad stripSub cover sweep
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,stripSub,sg,pc,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    exact seed_translate d (seed q hq) k
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨M',enough⟩ := pressure_small (by norm_num : (0:ℝ) < 1/4) 2 K (μ*(P-Q)) (μ*(P-H))
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v₀,w₀,x,mx,y,my,rx,ry,lo,hi,sg',ky,xy,yx,β,pb,cur,tr⟩ :=
    out μ P Q H τ (max M M') pm pq qh pt
  obtain ⟨m,n⟩ := max_lt_iff.mp ml
  obtain ⟨a₁,a₂⟩ := enough L u t n pu (lt_trans (by positivity) lt) e h
  have ix : |x-κ| < 1/4 := by linarith
  have iy : |y-κ| < 1/4 := by linarith
  have fx := retained_offset d mx
  have fy := retained_offset d my
  have v := upgrade (self_subset_thickening pδ _) v₀
  have w' := upgrade (self_subset_thickening pε _) w₀
  exact ⟨L,pl,m,u,t,pu,lt,e,h,lipschitz_branch d af pf pc rad v,
    lipschitz_branch d af pf pc rad w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr⟩

theorem drop_return_radius (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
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
              DropTraces d L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,
    f,r,σ,c,cf,af,pf,eq,rad,stripSub,sg,pc,seed,out⟩ := centered_return_radius ε he small
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad stripSub
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,
    f,r,σ,c,cf,af,pf,eq,rad,stripSub,sg,pc,seed,?_⟩
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,β,pb,cur,tr⟩ :=
    out μ P Q H τ M pm pq qh pt
  obtain ⟨A,Y,V,W,_,rest⟩ := tr
  have sep : SeparatedTraces p S w L μ P Q H (u^3) t x y r' d' β δ N u ε' E g := ⟨A,Y,V,W,rest⟩
  exact ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,drop_traces d pm pl o sg st ex (cores 1 one_pos).outer inside as' af pf rad eq stripSub pc
      v.1 w'.1 ix iy pr' pd' in2.1 in2.2.1 fx fy sep⟩

end PlasmaLean.Circular.Construction.Flow
