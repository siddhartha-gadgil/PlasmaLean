/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorControl

/-! # Physical return from an approximate exterior chart at finite pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open Stress PhaseData
open scoped Classical

/-- The physical winding β belongs to the shell. The predictor winding ξ
is independent and may be zero, even for a nonzero shell current. -/
def Physical {t m M ξ : ℝ} (S : MetricSheet t m M ξ)
    (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space) (x β f E : ℝ) :=
  ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    (∀ U, range (torusMap A c) ⊆ U → StackDomains R z A c domain V U) ∧
    ∃ J Y ψ, Chart (torusMap A c) (G ∘ torusMap A c) J Y ψ ∧
      S.g = induced J Y ∧ Margin ψ x f E

/-- All requirements at the second interface. The analytical iteration
scale D only needs to dominate the small search width. -/
def Return (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space) (η t a b β : ℝ) :=
  ∃ (γ δ D C r N m M σ E ξ : ℝ) (S : ℝ → MetricSheet t m M ξ),
    0 < γ ∧ 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ (S a).U.HasPeriod b 0 ∧ 0 < D ∧ C*D < r ∧ 2*δ ≤ D ∧
    0 < m ∧ 0 < M ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → Controlled (S y) (S x) D C r N E f x y) ∧ σ ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      ∀ f ∈ threeWindow γ δ b, Physical (S x) R z V G x β f E

theorem Return.solve {R z : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {η t a b β μ P Q H L : ℝ}
    (d : Return R z V G η t a b β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq : L^2*t = μ*(Q-H)) :
    CancellingReturn R z V F G L μ P Q H a b β := by
  obtain ⟨γ,δ,D,C,r,N,m,M,σ,E,ξ,S,pg,bd,pd,center,p,sm,wd,hm,hM,data,side,phys⟩ := d
  have win : Window S η γ δ a b D C r N :=
    ⟨pg,bd,pd,center,p,sm,wd,hm,hM,fun f hf x hx y hy lt => (data f hf x hx y hy lt).secant⟩
  obtain ⟨_,u,mu,au⟩ := win.right hp ha
  obtain ⟨l,pl,go⟩ := Metric.eventually_nhds_iff.mp phys
  filter_upwards [win.choose hp ha hb,(eventually_lt_nhds pl).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr au)).filter_mono nhdsWithin_le_nhds] with h ok hd hu
  obtain ⟨⟨v,hv,w,hw,plus⟩,⟨j,hj,k,hk,minus⟩⟩ := ok
  have pick : ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b (period S) x y := by
    rcases lt_or_gt_of_ne side with neg|pos
    · refine ⟨j,k,?_,?_,mul_pos_of_neg_of_neg neg (sub_neg.mpr hj.2),minus⟩
      all_goals rw [abs_lt]; constructor <;> linarith only [hj.1,hj.2,hk.1,hk.2]
    refine ⟨v,w,?_,?_,mul_pos pos (sub_pos.mpr hv.1),plus⟩
    all_goals rw [abs_lt]; constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2]
  obtain ⟨x,y,dx,dy,sign,e⟩ := pick
  obtain ⟨A,c,emb,⟨seed⟩,nest,apart,tor,reg,J,Y,ψ,chart,met,margin⟩ :=
    go (y := x) (by rw [Real.dist_eq]; exact dx.trans hd) e.mem.1 sign y e.mem.2
  have xu : x < u := by linarith only [hu,(abs_lt.mp dx).2]
  have sol := (data y e.mem.2 u mu x e.mem.1 xu).zero hm hM (sub_eq_zero.mp e.cancel)
  obtain ⟨tr,gap⟩ := chart.separated seed (S x) met margin sol
  refine ⟨x,y,dx,dy,fun ex => by simp [ex] at sign,e.irrational₁,e.irrational₂,
    ⟨γ,pg,e.mem.1.1,e.mem.2.1⟩,A,c,emb,seed.ak,nest,apart,tor,⟨seed⟩,marked_meridian seed L,
    angled_stack reg vf vg tf tgi ?_ pm ji tr (S x).pos eq (tr.collar seed.ak emb) gap⟩
  intro q
  obtain ⟨s,ps,val⟩ := seed.vel q
  exact ⟨(L/s) • (x,1),by rw [map_smul,val,smul_smul,div_mul_cancel₀ _ ps.ne']; rfl⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
