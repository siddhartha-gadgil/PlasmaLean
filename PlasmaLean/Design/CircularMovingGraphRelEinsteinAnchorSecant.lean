/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorTest

/-! # Changing the predicted exterior frequency along a physical secant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {t m M β : ℝ} {S T : MetricSheet t m M β}
    {x y D C r R f : ℝ}

/-- The test may be centered at any pair of predicted frequencies X,Y.
The secant k normalizes both the Newton scale and the twist bounds. -/
def Secant (S T : MetricSheet t m M β) (D C r R f x y : ℝ) :=
  ∃ X Y k : ℝ, 0 < k ∧ X-Y = k*(x-y) ∧ |Y-f| ≤ k*D ∧
    Test S T (k*D) (C/k^2) (r/k) (R/k) f X Y

def Row (D C r R x y left right : ℝ) :=
  ∃ (F : ℂ → ℂ) (a : ℂ) (v : ℝ), r ≤ v ∧ v ≤ R ∧
    (F 1).re = left ∧ (F (1+(((x-y)/D : ℝ):ℂ))).re = right ∧
    DifferentiableOn ℂ F (ball 0 4) ∧
    ∀ z ∈ ball (0:ℂ) 4, ‖F z - (a+(z-1)*((-(D*v):ℝ):ℂ))‖ ≤ C*D^2

theorem row {X Y k l h : ℝ} (pk : 0 < k) (e : X-Y = k*(x-y))
    (d : PairInput (k*D) (C/k^2) (r/k) (R/k) f X Y l h) :
    Row D C r R x y l h := by
  obtain ⟨q,u,w,A,B,J,N,Q,b,rad,pq,lo,hi,init,prep,seed,bd,cost,st,en⟩ := d
  obtain ⟨G,g0,gs,gu⟩ := Setup.iterate init prep
  have s : u.Sequence w G := ⟨g0,gs,gu⟩
  obtain ⟨F,hol,lim⟩ := s.period_limit seed
  have sub : ball (0:ℂ) 4 ⊆ ball (0:ℂ) q.ρ := ball_subset_ball rad
  refine ⟨F,b-((Y:ℂ)-f)/Q,1/Q*k,(div_le_iff₀ pk).mp lo,(le_div_iff₀ pk).mp hi,
    ?_,?_,hol.mono sub,?_⟩
  · simpa only [Complex.ofReal_one] using s.slice_period st (lim _ st.1).2
  · have eq : (X-Y)/(k*D) = (x-y)/D := by rw [e,mul_div_mul_left _ _ pk.ne']
    simpa only [Complex.ofReal_add,Complex.ofReal_one,eq] using s.slice_period en (lim _ en.1).2
  intro z hz
  have bound := (s.period_affine pq seed bd (sub hz) (lim _ (sub hz)).2).trans cost
  rw [show C/k^2 * (k*D)^2 = C*D^2 by field_simp] at bound
  rw [show b - ((Y:ℂ)-f)/Q + (z-1)*((-(D*(1/Q*k)):ℝ):ℂ) =
      b - ((Y:ℂ)+(z-1)*((k*D:ℝ):ℂ)-f)/Q by push_cast; ring]
  exact bound

theorem Secant.realize (d : Secant S T D C r R f x y) (pm : 0 < m) (pM : 0 < M)
    (width : x-y ≤ D) :
    S.relative.AnalyticPeriod f (S.relative.period f) ∧
    T.relative.AnalyticPeriod f (T.relative.period f) ∧
    Row D C r R x y (S.relative.period f) (T.relative.period f) := by
  obtain ⟨X,Y,k,pk,e,close,test⟩ := d
  obtain ⟨a,b,h⟩ := test.surface.realize pm pM
    (e.trans_le (mul_le_mul_of_nonneg_left width pk.le)) close
  exact ⟨a,b,row pk e h⟩

/-- In particular, a constant shift can be arbitrarily large relative to D.
Only the error of the shifted predictor must fit within D. -/
theorem translated {a b δ : ℝ} (hx : |y-a| ≤ δ) (hf : |f-b| ≤ δ)
    (width : 2*δ ≤ D)
    (test : Test S T D C r R f (x-a+b) (y-a+b)) :
    Secant S T D C r R f x y := by
  refine ⟨x-a+b,y-a+b,1,one_pos,by ring,?_,by simpa⟩
  rw [abs_le] at hx hf ⊢
  constructor <;> linarith


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
