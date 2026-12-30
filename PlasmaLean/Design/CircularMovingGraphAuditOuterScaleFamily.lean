/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterCentral
public import PlasmaLean.Design.CircularMovingGraphAuditOuterScaling

/-! # Simultaneous moving-family and secant estimates at the physical pressure scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}

open WindingAudit

/-- Uniform proposition at the physical amplitude ℓ. The field on the collar
and its torus values are expressed in units of ℓ. The primary pressure step
is u³, the total is t, and the outer step is t-u³. The constants m, M and
the inverse-label interval [1/2,2] are fixed before γ. For any given
constant K the conclusion covers all central labels satisfying the two
scale bounds, including |y-ι| ≤ Kt from the zero-period construction. -/
theorem moving_scales (d : SectionWitness F R z ι) (o : IrrationalTorus p R z ι)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    {a l η η₀ : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a l)
    (k : ι ∈ retained η₀ 1) (pg : 0 < 2*η) (lg : 2*η < η₀) :
    ∃ (g : Surface (induced (torusMap R z) (target p ∘ torusMap R z)) ι)
      (ρ s₀ C₀ r m₀ M₀ L D δ N : ℝ) (J : ℝ → Lift) (A : ℝ → ℂ → Angular),
      WindingAudit.Family g η ρ s₀ C₀ r m₀ M₀ L D J A ∧
      patch ι (2*η) ρ = retained η 3 ∩ Icc (ι-ρ) (ι+ρ) ∧
      m₀ ≤ M₀ ∧ (∃ seed : ImmersedSeed (torusMap R z) (target p ∘ torusMap R z) ι,
        physical J A ι 0 = seed.F) ∧ (J ι 0).b = 0 ∧
      0 < δ ∧ 0 < N ∧ WindingCollar R z (target p) ι η ρ r δ N J A ∧
      ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ γ ∈ Ioc (0:ℝ) η,
        ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ μ P Q K : ℝ, 0 < μ → Q < P → 0 < Q → 0 < K →
        ∀ᶠ ℓ : ℝ in atTop, ∀ u t x y : ℝ,
        0 < u → 0 < t → ℓ^2*u^3 = μ*(P-Q) → ℓ^2*t = μ*P →
        x ∈ retained η 3 → |x-ι| < 2*u^2 → |y-ι| ≤ K*t →
        let V := thickening δ (range (torusMap R z))
        let β := (J x (u^3:ℝ)).b.re
        x ∈ patch ι (2*η) ρ ∧ |u^3| < ρ/2 ∧ t-u^3 = μ*Q / ℓ^2 ∧
        ∃ (Y : WindingTrace (torusMap R z) (target p ∘ torusMap R z) (u^3) x r β)
          (B : Space → Space), fderiv ℝ Y.F = fderiv ℝ (physical J A x (u^3)) ∧
          VacuumField V B ∧ (∀ q, B (torusMap R z q) = Y.X q) ∧
          (∀ q ∈ V, ‖B q-target p q‖ ≤ N*(|x-ι|+|u^3|) ∧
            ‖fderiv ℝ B q-fderiv ℝ (target p) q‖ ≤ N*(|x-ι|+|u^3|)) ∧
          Moving R z V B (t-u^3) x y β γ s C m M := by
  obtain ⟨seed⟩ := o.immersed ak
  obtain ⟨g,ρ,s₀,C₀,r,m₀,M₀,L,D,δ,N,J,A,f,patchEq,order,fix,zero,pδ,pN,col⟩ :=
    pressure_family o.2.2.2.2.1 vac o.in_domain seed k pg lg
  obtain ⟨le,ret⟩ := WindingAudit.threshold k pg lg
  obtain ⟨m,M,pm,ord,all⟩ := central_motion d o inside vac ak pδ cc (by linarith : 0 < η) le ret
  refine ⟨g,ρ,s₀,C₀,r,m₀,M₀,L,D,δ,N,J,A,f,patchEq,order,⟨seed,fix⟩,zero,pδ,pN,col,
    m,M,pm,ord,?_⟩
  intro γ hg
  obtain ⟨s,C,ε,ps,pC,pe,fit⟩ := all γ hg
  refine ⟨s,C,ps,pC,?_⟩
  intro μ P Q K pμ pq pQ pk
  let h := min (ρ/2) (min ε (ε/(2*N)))
  have ph : 0 < h := lt_min (half_pos f.disk) (by positivity)
  have bound : h ≤ ρ/2 ∧ h ≤ ε ∧ h ≤ ε/(2*N) := by simp only [← le_min_iff]; exact le_rfl
  filter_upwards [scaling_window (ι := ι) pμ pq pQ pk ph,eventually_gt_atTop (0:ℝ)]
    with ℓ step pℓ
  intro u t x y pu pt ea et hx nx ny V β
  obtain ⟨hu,cx,cy,ht,st,lt⟩ := step u t x y pu pt ea et nx ny
  have win : x ∈ patch ι (2*η) ρ := by
    rw [patchEq]
    refine ⟨hx,?_⟩
    rw [mem_Icc]
    constructor <;> linarith [(abs_lt.mp cx).1,(abs_lt.mp cx).2,bound.1]
  have val : |u^3| < ρ/2 := (abs_of_pos hu.1).trans_lt (hu.2.trans_le bound.1)
  obtain ⟨Y,B,df,vv,tx,cb⟩ := col x win _ val
  refine ⟨win,val,(eq_div_iff (by positivity : ℓ^2 ≠ 0)).mpr (by linear_combination et - ea),
    Y,B,df,vv,tx,cb,fit ⟨hu.1,hu.2.trans_le bound.2.1⟩ hx (cx.trans_le bound.2.1)
      (cy.trans_le bound.2.1) ht (st.trans_le bound.2.1) lt f.radius Y tx vv ?_⟩
  have small : N*(|x-ι|+|u^3|) ≤ ε := by
    rw [abs_of_pos hu.1]
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2*N)).mp bound.2.2,hu.2]
  exact fun q a => ⟨(cb _ a).1.trans small,(cb _ a).2.trans small⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
