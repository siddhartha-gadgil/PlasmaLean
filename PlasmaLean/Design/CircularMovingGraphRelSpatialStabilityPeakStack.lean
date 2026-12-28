/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMetric
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionBounded

/-! # Quantitative outer return through frequency selection -/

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


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open Flights

def MeasuredReturn (K : ℝ≥0) (R z : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H a b β Z : ℝ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ x ≠ a ∧
    Irrational x ∧ Irrational y ∧
    (∃ γ : ℝ, 0 < γ ∧ x ∈ retained γ 3 ∧ y ∈ retained γ 3) ∧ ∃ A c : ℝ → ℝ → ℝ,
    EmbeddedTorus A c ∧ PolarCover K (range (torusMap A c)) ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
    (∀ {t' r' y' : ℝ}, 0 < r' → L^2*t' = μ*(Q-H) →
      ∀ tr : WindingTrace (torusMap A c) (G ∘ torusMap A c) t' y' r' 0, ∀ z,
        ‖L • tr.X z - L • G (torusMap A c z)‖ ≤ Z) ∧
    CurvedStack R z A c V F G L μ P Q H y 0


theorem measured_stack {t η γ δ a b D C r N m M β : ℝ} {K : ℝ≥0}
    (S : ℝ → MetricSheet t m M β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (margin : 2*C*D^2 < r*|a-b|)
    (pg : 0 < γ) (bd : 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (p : 0 < D) (sm : C*D < r) (wd : 2*δ+|a-b| ≤ D)
    (hm : 0 < m) (hM : 0 < M)
    (data : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).QuadraticPair (S x) D C r N f x y)
    {R z : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space} {μ P Q H L : ℝ}
    {u w s : ℝ} {g : Label} {A : Map3}
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (emb : EmbeddedTorus R z)
    (v : WindingTrace (torusMap R z) A u a w β)
    (v' : WindingTrace (torusMap R z) A (t+u) b s 0)
    (val : ∀ q, G (torusMap R z q) = v.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, v.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (v.A q,q.2) = q.1)
    (le : (S a).r ≤ s)
    (fit : (S a).g = induced (torusMap R z ∘ relabel g) (G ∘ (torusMap R z ∘ relabel g)))
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq : L^2*t = μ*(Q-H))
    {ρ B₀ τ : ℝ} (pl : 0 < L) (ht : t ∈ Icc (0:ℝ) 1)
    (pr : 0 < ρ) (pb : 0 < B₀) (current : |L*(2*π*β)/μ| ≤ τ)
    (metric : ∀ z ∈ threeWindow γ δ a, (S z).g.RealBounds (S z).F ρ B₀)
    {σ : ℝ} (side : σ ≠ 0)
    (physical : ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      BoundedRealization K (S x) R z V G x) :
    MeasuredReturn K R z V F G L μ P Q H a b β (MetricSheet.currentPrice ρ B₀ m M μ τ (Q-H)) := by
  have ratio : 1 ≤ threeRatio D C r N (1/2) 2 m M := by
    let l := min (r-C*D) (1/(M*2^2))
    let h := max l (max (N+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*h/l
    have pl : 0 < l := lt_min (sub_pos.mpr sm) (by positivity)
    have ub : l ≤ h := le_max_left _ _
    rw [le_div_iff₀ pl]
    linarith
  have small : 8192*γ ≤ min η 1 := by nlinarith
  obtain ⟨ma,x,mx,ax⟩ := window_neighbor hp ha pg small pd
  have mb := (window_neighbor hp hb pg small pd).1
  have c := (data b mb x mx a ma ax).prepared.surface
  have dist : |a-b| ≤ D := by linarith
  have step : x-a ≤ D := by
    have l : |x-a| ≤ δ := mx.2
    linarith [le_abs_self (x-a),abs_nonneg (a-b)]
  have first := (c.realize hm hM step dist).1
  have iden : G ∘ (torusMap R z ∘ relabel g) = v.X ∘ relabel g := funext fun q => val _
  rw [iden] at fit
  have center := (S a).central_relabel v v' ak ag right left fit emb.immersion le hm hM first
  have zero := (S a).relative.period_eq hm hM ((S a).central center)
  have lower := c.lower hm hM dist
  rw [zero,abs_neg] at lower
  have strong : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).StrongPair (S x) D C r N f x y :=
    fun e me j mj k mk lt => (data e me j mj k mk lt).strong hm (by linarith)
  let B := fun z : ℝ × ℝ => (S z.1).relative.period z.2 - -β
  obtain ⟨d,dd,go⟩ := Metric.eventually_nhds_iff.mp physical
  let z' := x
  filter_upwards [(eventually_lt_nhds (sub_pos.mpr ax)).filter_mono nhdsWithin_le_nhds,
    separated_match S hp ha hb pg bd pd center p sm wd hm hM strong,
    (eventually_lt_nhds dd).filter_mono nhdsWithin_le_nhds] with h hlt ok hd
  obtain ⟨⟨u,hu,v,hv,plus⟩,⟨w,hw,k,hk,minus⟩⟩ := ok
  have pick : ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b B x y ∧ Setup.Separated (S x).relative y x β := by
    rcases lt_or_gt_of_ne side with neg|pos
    · refine ⟨w,k,?_,?_,mul_pos_of_neg_of_neg neg (sub_neg.mpr hw.2),minus⟩
      all_goals rw [abs_lt]; constructor <;> linarith [hw.1,hw.2,hk.1,hk.2]
    refine ⟨u,v,?_,?_,mul_pos pos (sub_pos.mpr hu.1),plus⟩
    all_goals rw [abs_lt]; constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  obtain ⟨x,y,dx,dy,sign,e,sep⟩ := pick
  obtain ⟨A,c,emb,cov,⟨seed⟩,nest,apart,tor,met,reg⟩ := go (y := x) (by rw [Real.dist_eq]; exact dx.trans hd) e.mem.1 sign
  have distance : |x-y| ≤ D := by
    have lx : |x-a| ≤ δ := e.mem.1.2
    have ly : |y-b| ≤ δ := e.mem.2.2
    rw [abs_le] at lx ly ⊢
    constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  have lt : x < z' := by unfold z'; linarith [(abs_lt.mp dx).2]
  have velocity := (strong y e.mem.2 z' mx x e.mem.1 lt).controlled_tilt hm hM distance
    (sub_eq_zero.mp e.cancel)
  obtain ⟨tr,gap⟩ := separated_trace (S x) met seed sep
  have st : AngledStack R z A c V F G L μ P Q H y 0 := by
    refine angled_stack reg vf vg tf tgi ?_ pm ji tr (S x).pos eq (tr.collar seed.ak emb) gap
    intro l
    obtain ⟨s,ps,val⟩ := seed.vel l
    exact ⟨(L/s) • (x,1),by rw [map_smul,val,smul_smul,div_mul_cancel₀ _ ps.ne']; rfl⟩
  exact ⟨x,y,dx,dy,fun ex => by simp [ex] at sign,e.irrational₁,e.irrational₂,
    ⟨γ,pg,e.mem.1.1,e.mem.2.1⟩,A,c,emb,cov,seed.ak,nest,apart,tor,⟨seed⟩,
    marked_meridian seed L,fun pr' eq' tr => MetricSheet.controlled_pressure met seed
      (metric x e.mem.1) pr pb ht hm hM velocity pl pm eq current tr pr' eq',st.curve e.irrational₂ seed⟩

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
