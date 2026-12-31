/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterTori
public import PlasmaLean.Design.CircularMovingCancellation

/-! # Uniform outer estimates on the actual swept tori -/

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

variable {p : Poly} {F : Flow p (2 * π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}

def Moving (R z : ℝ → ℝ → ℝ) (V : Set Space) (B : Space → Space)
    (t x y β γ s C m M : ℝ) :=
  ∃ (K : ℝ → Map3) (δ τ : ℝ) (S : ℝ → MetricSheet t m M β),
    0 < δ ∧ 2*δ+|x-y| ≤ √t ∧
    Tori R z V B K x γ δ s C τ ∧
    OuterAudit.Family K B S (threeWindow γ δ x) (threeWindow γ δ y) s C

/-- Estimate for a physical field on the fixed collar. Only the two central
slopes need retention with constant η. All moving slopes have the prescribed
later constant γ, with no smallness buffer imposed on γ. -/
theorem moving_family (d : SectionWitness F R z ι) (o : IrrationalTorus p R z ι)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) {δ : ℝ} (pδ : 0 < δ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2 * π)) (pr : 0 < r)
    (eq : range (fun x => d.chart.C (x, f x)) = range d.Z) (sub : band f r ⊆ strip d)
    (pc : 0 < c) {σ a l η s₀ r₀ : ℝ} {B₀ : Space → Space}
    (sg : |σ| = 1) (cc : ConfiningCore B₀ R z a l)
    (pe : 0 < η) (ps : 0 < s₀) (p₀ : 0 < r₀) :
    let V := thickening δ (range (torusMap R z))
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ γ ∈ Ioc (0:ℝ) η,
      ∃ s C ε : ℝ, 0 < s ∧ 0 < C ∧ 0 < ε ∧
      ∀ {n t v x y β : ℝ} {B : Space → Space},
        PeriodBranch d f r σ c V n → n ≤ ε → v ≤ 1 →
        x ∈ retained η 3 → |x-ι| < 1/4 → |y-ι| < 1/4 →
        t ∈ Ioc (0:ℝ) 1 → √t < ε → |x-y| < √t →
        ∀ tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) v x r₀ β,
        InverseControl tr.A s₀ → (∀ q, B (torusMap R z q) = tr.X q) → VacuumField V B →
        (∀ b ∈ V, ‖B b - target p b‖ ≤ n ∧ ‖fderiv ℝ B b - fderiv ℝ (target p) b‖ ≤ n) →
        Moving R z V B t x y β γ s C m M := by
  intro V
  obtain ⟨τ,st,ex⟩ := exterior_side d o cc inside af.continuous pf eq pr sub
  obtain ⟨imm⟩ := o.immersed ak
  obtain ⟨R₀,C₀,pR,pB,control⟩ := real_central imm p₀
  obtain ⟨m,M,pm,ord,run⟩ := metric_families (B₀ := C₀) pe pR ι
  refine ⟨m,M,pm,ord,?_⟩
  intro γ hg
  obtain ⟨pg,gγ,lg⟩ := auxiliary_bounds pe hg.1
  obtain ⟨b,N,h,E,ε,pb,pn,ph,pE,pε,launch⟩ :=
    sweep_control d o inside vac ak pδ af pf pr eq sub pc pg lg ps pB
  obtain ⟨s,C,e,hs,hC,ep,build⟩ := run γ hg b N pb pn
  refine ⟨min s h,max C E,min ε e,lt_min hs ph,hC.trans_le (le_max_left _ _),
    lt_min pε ep,?_⟩
  intro n t v x y β B br small hv mx ix iy ht tiny wide tr inv val vv bd
  have ma := smaller (gγ.trans hg.2) mx
  obtain ⟨H,branch,w,D,l',Y,pin,α,J,pα,seeds,geo,ac⟩ :=
    launch sg ex cc br (small.trans (min_le_left _ _)) ix p₀ ma tr inv val vv bd
  have cov := self_subset_thickening pδ (range (torusMap R z))
  obtain ⟨a',Z,same,az,right,left,align⟩ :=
    branch.aligned inside o ak tr p₀ vv cov val (retained_irrational pe (retained_offset d mx))
  let K := stripSurface d B Y
  have base : (induced (K x) (B ∘ K x)).RealBounds (J x) R₀ C₀ := by
    obtain ⟨a₀,ej⟩ := seeds x ⟨ma,by simp [pα.le]⟩
    rw [ej]
    have eqA : K x = torusMap R z ∘ relabel Z := pin.physical.1.trans align
    have val' : ∀ q, B (torusMap R z q) = a'.X q := by rw [same]; exact val
    have ev : B ∘ (torusMap R z ∘ relabel Z) = a'.X ∘ relabel Z := funext fun q => val' _
    clear ej
    revert a₀
    unfold K at eqA ⊢
    rw [eqA,ev]
    exact control a' az right hv le_rfl
  obtain ⟨u,pu,ua,ctrl⟩ := ac (fun q _ => (base.determinant q).2)
  have side : -(τ*σ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (by intro e'; simp [e'] at st) (by intro e'; simp [e'] at sg))
  obtain ⟨px,pt⟩ := jump_inverse_periods a' left right
  have labels := geo.1.normalized_window ph pα ma o (pin.physical.1.trans align)
    (continuousOn_univ.mp az.continuousOn) px pt
  obtain ⟨d₁,p₁,fg⟩ := enclosed branch pin labels side
  let v' := min u d₁
  have subset : threeWindow (auxiliary η γ) v' x ⊆ threeWindow (auxiliary η γ) u x :=
    fun _ z => ⟨z.1,le_trans z.2 (min_le_left u d₁)⟩
  obtain ⟨δ',pd,du,sz,S,a⟩ := build _ (le_max_left C E) (K := K) (G := B)
    (lt_min pu p₁) mx ix iy ht (tiny.trans_le (min_le_right _ _)) wide
    (fun i hi => seeds i ⟨hi.1,le_trans (subset hi).2 ua⟩) (ctrl.restrict subset) base
  have inc : threeWindow γ δ' x ⊆ threeWindow (auxiliary η γ) α x :=
    fun _ z => ⟨smaller gγ z.1,le_trans z.2
      (du.trans ((min_le_left u d₁).trans ua))⟩
  exact ⟨K,δ',_,S,pd,sz,fg gγ (du.trans (min_le_right _ _))
    (geo.1.narrow inc (min_le_right _ _) (le_max_right _ _))
    (geo.2.narrow inc (min_le_right _ _) (le_max_right _ _)),
    narrow a (min_le_left _ _)⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
