/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthGeometry

/-! # One kinetic budget for the exact matched-width criterion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- The same kinetic bounds and correction apply across the full admissible
width range, including the exact lower endpoint. -/
structure Fixed (b : Family J x q M 10) (W : Set Space) (D : ℝ → Ray.MatrixField)
    (δ : ℝ) : Prop where
  radius : δ ∈ Ioc (0:ℝ) 1
  price : ∀ r ∈ Ioc (0:ℝ) δ, threshold J x q r (D r) ∈ Ioc (0:ℝ) (b.w₀ / 2)
  sign : ∀ {w L : ℝ}, 0 < w → 0 < L → w/L ≤ δ →
    ((∀ p, 0 ≤ Matched.launch x q (J.state w L (D (w/L))) p) ↔
      threshold J x q (w/L) (D (w/L)) ≤ w)
  load : ∀ {w L : ℝ}, 0 < w → 0 < L → w/L ≤ δ →
    threshold J x q (w/L) (D (w/L)) ≤ w → Nonempty (Loaded b W D w L)

theorem Geometry.family {δ : ℝ} (g : Geometry J W M D δ)
    (x : Zone v.a c 1) (y : Zone v.a c 0.9) (p : 0 < q) :
    ∃ b : Family J x q M 10, Covers b y ∧ ∃ h : ℝ, Fixed b W D h := by
  obtain ⟨A,R',e⟩ := Column.shared x y
  obtain ⟨R,pr,inc⟩ := Resolved.radius v
  obtain ⟨η,w₀,Rₘ,C,K,F,h⟩ := ready J x p M
  obtain ⟨b,r,d,a,i⟩ := h.positive
  have j := h.range.1
  obtain ⟨P,P₀,N,Q,m,t,hc,hq,pp,pm,pn,l,lq,bx,src⟩ :=
    budgets x q (max (2*C*K) A) (max Rₘ R') 10 (by norm_num)
  refine ⟨⟨Rₘ,2*C,K,F,w₀,R,P,P₀,N,Q,⟨r,by positivity,a,i,b,pr⟩,
    ⟨(le_max_left _ _).trans m,(le_max_left _ _).trans t,hc,hq,pp,pm,pn,l,lq⟩,
    inc,?_,bx,src⟩,⟨A,R',e,(le_max_right _ _).trans m,(le_max_right _ _).trans t⟩,
    min δ η,⟨lt_min g.scale j,(min_le_right _ _).trans h.range.2⟩,?_,?_,?_⟩
  · intro w hw
    have pw := b.trans_le hw
    filter_upwards [LaunchStress.shrink w j,eventually_ge_atTop w] with L k pl
    have u := pw.trans_le pl
    refine ⟨u,pl,?_⟩
    intro S a
    have c := h.improve ⟨div_pos pw u,k⟩ S a
    exact Resolved.profile ((h.realize pw u k S a).2
      (c.2.trans ((half_le_self b.le).trans hw)))
  · intro t m
    obtain ⟨u,w⟩ := le_min_iff.mp m.2
    exact h.improve ⟨m.1,w⟩ _ (g.correction t ⟨m.1,u⟩)
  · intro w L pw pl k
    obtain ⟨u,w⟩ := le_min_iff.mp k
    exact (h.realize pw pl w _ (g.correction _ ⟨div_pos pw pl,u⟩)).1
  intro w L pw pl k z
  obtain ⟨u,e⟩ := le_min_iff.mp k
  have cor := g.correction _ ⟨div_pos pw pl,u⟩
  have s := (h.realize pw pl e _ cor).2 z
  obtain ⟨a⟩ := Resolved.profile s
  have le := (div_le_one pl).mp (e.trans h.range.2)
  exact ⟨⟨pw,pl,le,cor,a,g.initial pw pl u x i s⟩⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
