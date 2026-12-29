/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTen

/-! # Kinetic budgets covering both homogeneous references -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}
variable {S : Space → Space →ₗ[ℝ] Space}
   {u : Mollifier.Traces v} {J : Mollifier.Gaps u} {Rₘ C K D : ℝ}

open Mollifier

theorem family_cover (J : Gaps u) (x : Zone v.a c 1)
    (pe : 0 < e) (pt : 0 < T) (K₀ M P' : ℝ) :
    ∃ b : Family J x e K₀ T, M ≤ b.P.A ∧ P' ≤ b.P₀ := by
  obtain ⟨R,pr,inc⟩ := radius v
  obtain ⟨w₀,Rₘ,C,K,D,b,r,d,a,i,h⟩ := J.realize_device x pe K₀
  obtain ⟨P,P₀,N,Q,m,j,hc,hq,p,pm,pn,l,lq,bx,src⟩ :=
    budgets x e (max (C*K) M) (max Rₘ P') T pt.le
  refine ⟨⟨Rₘ,C,K,D,w₀,R,P,P₀,N,Q,⟨r,d,a,i,b,pr⟩,⟨(le_max_left _ _).trans m,(le_max_left _ _).trans j,hc,hq,p,pm,pn,l,lq⟩,
    inc,?_,bx,src⟩,(le_max_right _ _).trans m,(le_max_right _ _).trans j⟩
  intro w hw
  filter_upwards [h w hw,eventually_ge_atTop w] with Λ j pl
  exact ⟨(b.trans_le hw).trans_le pl,pl,fun S hs => profile (j S hs)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
