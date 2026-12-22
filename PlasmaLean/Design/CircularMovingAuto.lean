/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLower

/-! # Metric comparisons with a quantitative angle margin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)

def QuadraticPair (T : MetricSheet t m M β) (D C r R freq x y : ℝ) :=
  ∃ (q : Plan) (A B J Q : ℝ) (d : S.Comparison T q x y D A B J Q) (w : Allowed q freq),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    2*((w.atStep 0).slope (81*A+81*A) * D^2 + 2*q.run.budget.tailFactor*q.e^2) ≤ C*D^2 ∧
    81*B ≤ m*(C/3) ∧
    d.pair.setup.Tube freq ∧ S.g.ShiftMargin t q.r S.r S.F ∧ T.g.ShiftMargin t q.r T.r T.F

variable {T : MetricSheet t m M β} {D C r R freq x y : ℝ}

theorem QuadraticPair.prepared {S : MetricSheet t m M β} (p : S.QuadraticPair T D C r R freq x y) :
    S.PreparedPair T D C r R freq x y := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,_,_,rest⟩ := p
  exact ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,rest⟩

theorem QuadraticPair.strong {S : MetricSheet t m M β} (p : S.QuadraticPair T D C r R freq x y)
    (pm : 0 < m) (gap : C*D^2 < |β|) : S.StrongPair T D C r R freq x y := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,u,v,rest⟩ := p
  refine ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,u.trans gap.le,?_,rest⟩
  exact (mul_le_mul_of_nonneg_right v (sq_nonneg D)).trans_lt
    (by linarith [mul_lt_mul_of_pos_left gap pm])

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton

namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist


open CoilControl

def QuadraticGeometry (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space)
    (η t a b β s : ℝ) (g : Label) :=
  ∃ (γ δ D C r N m M σ : ℝ) (S : ℝ → MetricSheet t m M β),
    2*C*D^2 < r*|a-b| ∧ 0 < γ ∧ 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ (S a).r ≤ s ∧
    (S a).g = induced (torusMap R z ∘ relabel g) (G ∘ (torusMap R z ∘ relabel g)) ∧ 0 < D ∧ C*D < r ∧ 2*δ+|a-b| ≤ D ∧
    0 < m ∧ 0 < M ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).QuadraticPair (S x) D C r N f x y) ∧ σ ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      OuterRealization (S x) R z V G x


theorem QuadraticGeometry.prepare {R z : ℝ → ℝ → ℝ} {V : Set Space} {G : Space → Space}
    {η t u a b β r s : ℝ} {g : Label} {B : Map3}
    (d : QuadraticGeometry R z V G η (t-u) a b β s g)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (emb : EmbeddedTorus R z)
    (v : WindingTrace (torusMap R z) B u a r β) (w : WindingTrace (torusMap R z) B t b s 0)
    (val : ∀ q, G (torusMap R z q) = v.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, v.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (v.A q,q.2) = q.1) : ReturnGeometry R z V G η (t-u) a b β s g := by
  obtain ⟨γ,δ,D,C,r',N,m,M,σ,S,margin,pg,bd,pd,le,eq,p,sm,wd,hm,hM,data,side,phys⟩ := d
  refine ⟨γ,δ,D,C,r',N,m,M,σ,S,pg,bd,pd,le,eq,p,sm,wd,hm,hM,?_,side,phys⟩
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
  intro e me j mj k mk lt
  exact (data e me j mj k mk lt).strong hm (by linarith)

end PlasmaLean.Circular.Construction.Flow
