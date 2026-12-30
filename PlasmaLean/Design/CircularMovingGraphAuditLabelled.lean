/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingCancellation

/-! # The winding class through the choice of cancelling periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

/-- The meridian winds once counterclockwise about the reference circle, and
the azimuthal label has zero poloidal winding. -/
def Normalized (R z : ℝ → ℝ → ℝ) : Prop :=
  ∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ

def LabelledOuter {t m M β : ℝ} (S : MetricSheet t m M β)
    (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space) (x : ℝ) :=
  ∃ A c : ℝ → ℝ → ℝ, Normalized A c ∧ EmbeddedTorus A c ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    S.g = induced (torusMap A c) (G ∘ torusMap A c) ∧
    ∀ U, range (torusMap A c) ⊆ U → StackDomains R z A c domain V U

def LabelledReturn (R z : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H a b β : ℝ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ x ≠ a ∧
    Irrational x ∧ Irrational y ∧
    (∃ γ : ℝ, 0 < γ ∧ x ∈ retained γ 3 ∧ y ∈ retained γ 3) ∧ ∃ A c : ℝ → ℝ → ℝ, Normalized A c ∧
    EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
    AngledStack R z A c V F G L μ P Q H y 0

def LabelledGeometry (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space)
    (η t a b β s : ℝ) (g : Label) :=
  ∃ (γ δ D C r N m M σ : ℝ) (S : ℝ → MetricSheet t m M β),
    2*C*D^2 < r*|a-b| ∧ 0 < γ ∧ 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ (S a).r ≤ s ∧
    (S a).g = induced (torusMap R z ∘ relabel g) (G ∘ (torusMap R z ∘ relabel g)) ∧ 0 < D ∧ C*D < r ∧ 2*δ+|a-b| ≤ D ∧
    0 < m ∧ 0 < M ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).QuadraticPair (S x) D C r N f x y) ∧ σ ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      LabelledOuter (S x) R z V G x

theorem LabelledGeometry.prepare {R z : ℝ → ℝ → ℝ} {V : Set Space} {G : Space → Space}
    {η t u a b β r s : ℝ} {g : Label} {B : Map3}
    (d : LabelledGeometry R z V G η (t-u) a b β s g)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (emb : EmbeddedTorus R z)
    (v : WindingTrace (torusMap R z) B u a r β) (w : WindingTrace (torusMap R z) B t b s 0)
    (val : ∀ q, G (torusMap R z q) = v.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, v.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (v.A q,q.2) = q.1)
    {F : Space → Space} {μ P Q H L : ℝ}
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq₀ : L^2*(t-u) = μ*(Q-H)) :
    LabelledReturn R z V F G L μ P Q H a b β := by
  obtain ⟨γ,δ,D,C,r',N,m,M,σ,S,margin,pg,bd,pd,le,eq,p,sm,wd,hm,hM,data,side,phys⟩ := d
  have ratio : 1 ≤ threeRatio D C r' N (1/2) 2 m M := by
    let l := min (r'-C*D) (1/(M*2^2))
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
  rw [iden] at eq
  have total : WindingTrace (torusMap R z) B (t-u+u) b s 0 := by rwa [sub_add_cancel]
  have center := (S a).central_relabel v total ak ag right left eq emb.immersion le hm hM first
  have zero := (S a).relative.period_eq hm hM ((S a).central center)
  have lower := c.lower hm hM dist
  rw [zero,abs_neg] at lower
  have strong : ∀ e ∈ threeWindow γ δ b, ∀ j ∈ threeWindow γ δ a, ∀ k ∈ threeWindow γ δ a,
      k < j → (S k).StrongPair (S j) D C r' N e j k :=
    fun e me j mj k mk lt => (data e me j mj k mk lt).strong hm (by linarith)
  let B' := fun z : ℝ × ℝ => (S z.1).relative.period z.2 - -β
  obtain ⟨d,dd,go⟩ := Metric.eventually_nhds_iff.mp phys
  filter_upwards [separated_match S hp ha hb pg bd pd center p sm wd hm hM strong,
    (eventually_lt_nhds dd).filter_mono nhdsWithin_le_nhds] with h ok hd
  obtain ⟨⟨u,hu,v,hv,plus⟩,⟨w,hw,k,hk,minus⟩⟩ := ok
  have pick : ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b B' x y ∧ Setup.Separated (S x).relative y x β := by
    rcases lt_or_gt_of_ne side with neg|pos
    · refine ⟨w,k,?_,?_,mul_pos_of_neg_of_neg neg (sub_neg.mpr hw.2),minus⟩
      all_goals rw [abs_lt]; constructor <;> linarith [hw.1,hw.2,hk.1,hk.2]
    refine ⟨u,v,?_,?_,mul_pos pos (sub_pos.mpr hu.1),plus⟩
    all_goals rw [abs_lt]; constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  obtain ⟨x,y,dx,dy,sign,e,sep⟩ := pick
  obtain ⟨A,c,lab,emb,⟨seed⟩,nest,apart,tor,met,reg⟩ := go (y := x) (by rw [Real.dist_eq]; exact dx.trans hd) e.mem.1 sign
  obtain ⟨tr,gap⟩ := separated_trace (S x) met seed sep
  refine ⟨x,y,dx,dy,fun e => by simp [e] at sign,e.irrational₁,e.irrational₂,
    ⟨γ,pg,e.mem.1.1,e.mem.2.1⟩,A,c,lab,emb,seed.ak,nest,apart,tor,⟨seed⟩,marked_meridian seed L,
    angled_stack reg vf vg tf tgi ?_ pm ji tr (S x).pos eq₀ (tr.collar seed.ak emb) gap⟩
  intro l
  obtain ⟨s,ps,val⟩ := seed.vel l
  exact ⟨(L/s) • (x,1),by rw [map_smul,val,smul_smul,div_mul_cancel₀ _ ps.ne']; rfl⟩
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
