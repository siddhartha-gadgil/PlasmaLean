/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterNormalization

/-! # Uniform motion near an arbitrary admissible central winding -/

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


theorem central_motion (d : SectionWitness F R z ι) (o : IrrationalTorus p R z ι)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) {δ : ℝ} (pδ : 0 < δ)
    {a l η : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a l)
    (pe : 0 < η) (le : η ≤ 1) (ret : ι ∈ retained (2*η) 1) :
    let V := thickening δ (range (torusMap R z))
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ γ ∈ Ioc (0:ℝ) η,
      ∃ s C ε : ℝ, 0 < s ∧ 0 < C ∧ 0 < ε ∧
      ∀ {t v x y r' β : ℝ} {B : Space → Space},
        v ∈ Ioo (0:ℝ) ε → x ∈ retained η 3 → |x-ι| < ε → |y-ι| < ε →
        t ∈ Ioc (0:ℝ) 1 → √t < ε → |x-y| < √t → 0 < r' →
        ∀ tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) v x r' β,
        (∀ q, B (torusMap R z q) = tr.X q) → VacuumField V B →
        (∀ b ∈ V, ‖B b - target p b‖ ≤ ε ∧ ‖fderiv ℝ B b - fderiv ℝ (target p) b‖ ≤ ε) →
        Moving R z V B t x y β γ s C m M := by
  intro V
  have sub : range (torusMap R z) ⊆ V := self_subset_thickening pδ _
  have op : IsOpen (V ∩ domain) := isOpen_thickening.inter isOpen_domain
  obtain ⟨U,σ,c,θ,ou,cov,sg,pc,pθ,_,tw⟩ := uniform_twist d o inside vac op
    (subset_inter sub o.in_domain)
  have ins : U ⊆ Persist.strip d := by
    have u := tw (target p) (vac.mono op inter_subset_right)
      (fun _ _ => by simpa using pθ)
    exact fun q hq => (u.2 q hq).2.1
  obtain ⟨f,r,cf,pf,eq,rad,inc⟩ := annular_cover d ou ins cov
  have stripSub : band f r ⊆ Persist.strip d := by
    intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    simpa [Persist.strip] using ins hq
  have af := (profile d rad pf eq stripSub).1
  have upgrade {n : ℝ} (h : n < θ) : PeriodBranch d f r σ c V n := by
    have ann := on_band d (band_open cf r) inc (apply_twist d tw op inter_subset_left h)
    have center := central_branch d inside o ak cf pf eq rad stripSub sub ann
    have mark := mark_branch d inside o ak pf eq rad stripSub sub center
    have meet := intersect_branch d af pf rad stripSub sg pc mark
    have flank := flanked_branch d af pf sg pc rad (persistent_branch d meet)
    have sweep := swept_branch d inside o ak cf pf eq rad stripSub sub flank
    exact period_branch d inside o ak af pf eq rad stripSub sub sweep
  obtain ⟨seed⟩ := o.immersed ak
  obtain ⟨s₀,r₀,v₀,ps₀,p₀,pv,ctrl⟩ := regular_labels seed pe le ret
  obtain ⟨m,M,pm,ord,all⟩ :=
    moving_family d o inside vac ak pδ af pf rad eq stripSub pc sg cc pe ps₀ p₀
  refine ⟨m,M,pm,ord,?_⟩
  intro γ hg
  obtain ⟨s,C,e,ps,pC,ep,get⟩ := all γ hg
  let ε := min (1/4) (min v₀ (min e (θ/2)))
  have lim : ε ≤ 1/4 ∧ ε ≤ v₀ ∧ ε ≤ e ∧ ε ≤ θ/2 := by
    simp only [← le_min_iff]
    exact le_rfl
  refine ⟨s,C,ε,ps,pC,by unfold ε; positivity,?_⟩
  intro t v x y r' β B hv hx nx ny ht tiny wide pr tr val vv close
  obtain ⟨Y,ey,inv⟩ := ctrl v ⟨hv.1,hv.2.trans_le lim.2.1⟩ x hx
    (nx.trans_le lim.2.1) pr tr
  exact get (upgrade (lim.2.2.2.trans_lt (half_lt_self pθ))) lim.2.2.1
    (hv.2.le.trans (lim.1.trans (by norm_num))) hx (nx.trans_le lim.1)
    (ny.trans_le lim.1) ht (tiny.trans_le lim.2.2.1) wide Y inv
    (by rw [ey]; exact val) vv close

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
