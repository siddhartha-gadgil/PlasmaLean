/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAngleControl
public import PlasmaLean.Design.CircularScaledConstruction

/-! # Pointwise separation and common collars on both pressure branches -/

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

def SeparatedTraces (P : Poly) (R z : ℝ → ℝ → ℝ) (L μ p q s t u x y r d β δ N h ε E g : ℝ) :=
  let K := torusMap R z
  let B := L • target P
  ∃ (a : WindingTrace K (target P ∘ K) t x r β) (b : WindingTrace K (target P ∘ K) u y d 0)
    (V W : Space → Space), 0 < δ ∧ 0 < ε ∧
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

theorem IrrationalTorus.in_domain {P : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus P R z ι) : range (torusMap R z) ⊆ domain := by
  rintro _ ⟨⟨s,u⟩,rfl⟩
  have e : torusMap R z (s,u) = Axis.position u (R s u-1) (z s u) := by
    unfold torusMap
    simpa using cyl_position u (R s u-1,z s u)
  rw [e]
  exact position_mem _ _ _ (by linarith [(h.2.1 1 one_pos).R_pos s u])

theorem section_trace_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      (∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ), (∀ x, d.Z x ∈ F.LaunchDomain)) ∧
      ∃ K δ N ε' E g : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ r d β : ℝ, 0 < r ∧ 0 < d ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              SeparatedTraces p S w L μ P Q H (u^3) t x y r d β δ N u ε' E g := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d₁,d₂,ds,es,fl,_,_⟩ :=
    analytic_flow_construction ε he small
  have ar := d₁.upgrade ds fl d₁.has_competitor
  have as' := d₂.upgrade es fl d₂.has_competitor
  obtain ⟨r,c,C,δ,N,pr,pc,_,pδ,pN,branch⟩ := o.uniform_branch_of_analytic vac as' in2
  obtain ⟨seed⟩ := o.immersed as'
  have irr := CoilControl.retained_irrational (by linarith [in2.1] : 0 < 2*η) in2.2.2
  obtain ⟨g,pg,ang⟩ := o.angle_control vac o.in_domain seed irr pc pN
  obtain ⟨d,K,ε',E,pd,pk,pε,pE,T,_,lim,total⟩ := uniform_total o.2.2.2.2.1 vac o.in_domain
    seed in2.1 in2.2.1 in2.2.2
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    ⟨F,d₂,es⟩,K,δ,N,ε',E,g/2,pk,pδ,pN,pε,pE,half_pos pg,?_⟩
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
  obtain ⟨x,mx,lo,hi,sg,β,bg,bl,bh,A,V,vv,val,bd⟩ := pick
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
    e,f,x,mx,y,my,ix,iy,lo,hi,sg,drift,lower,upper,r,d,β,pr,pd,bg,smallL β nz bh,
    A,Y,V,W,pδ,pε,val,wb,winding_balance hh o mid A pδ vv val pm e,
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

theorem separated_trace_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ r d β : ℝ, 0 < r ∧ 0 < d ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              SeparatedTraces p S w L μ P Q H (u^3) t x y r d β δ N u ε' E g := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',_,out⟩ :=
    section_trace_construction ε he small
  exact ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',out⟩

end PlasmaLean.Circular.Construction.Flow
