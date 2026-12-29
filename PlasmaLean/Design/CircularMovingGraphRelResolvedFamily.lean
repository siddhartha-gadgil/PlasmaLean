/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedProfile

/-! # Uniform kinetic parameters for every admissible correction on one device -/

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

/-- One set of constants for all corrections with a fixed relative bound.
The same launch is used before choosing the stopping radius, sensor,
interaction kernel and angular diffusion step. -/
structure Family (J : Gaps u) (x : Zone v.a c 1) (e K₀ T : ℝ) where
  Rₘ : ℝ
  C : ℝ
  K : ℝ
  D : ℝ
  w₀ : ℝ
  R : ℝ
  P : Parameters
  P₀ : ℝ
  N : ℝ
  Q : ℝ
  positive : 0 < Rₘ ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧ 0 < w₀ ∧ 0 < R
  compatible : C*K ≤ P.A ∧ Rₘ ≤ P₀ ∧ P.c = c ∧ P.q = 0.01 ∧
    0 < P.A ∧ 0 < P₀ ∧ 0 ≤ N ∧ P₀ ≤ Q ∧ max 215000 Rel.Transfer.Sensors.reach ≤ Q
  volume : ∀ {w Λ : ℝ}, 0 < Λ → w ≤ Λ → gas v w Λ ⊆ closedBall 0 (Λ*R)
  profile : ∀ w : ℝ, w₀ ≤ w → ∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧ w ≤ Λ ∧
    ∀ S, Correction J (w/Λ) K₀ S → Nonempty (Profile J x e w Λ Rₘ C K D S)
  box : 0 ≤ P.A+T*N
  source : ∀ F, ∀ g : Rel.Collision.A+7000 ≤ F,
    let s := Sensors.radial (P.A+T*N) box F g
    Nonempty (Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta v.a.p) (s.gain v.a.p P)))

theorem family (v : Device τ β) (x : Zone v.a c 1)
    (pe : 0 < ε) (pt : 0 < T) :
    ∃ (u : Traces v) (J : Gaps u), ∀ K₀ ≥ (0 : ℝ),
    Nonempty (Family J x (Mild.Pulse.Spatial.chargeUnit ε) K₀ T) := by
  obtain ⟨u,J,g⟩ := prepared_device v x pe
  obtain ⟨R,pr,inc⟩ := radius v
  refine ⟨u,J,?_⟩
  intro K₀ k
  obtain ⟨w₀,Rₘ,C,K,D,b,r,d,a,i,h⟩ := g K₀ k
  obtain ⟨P,P₀,N,Q,m,j,hc,hq,p,pm,pn,l,lq,bx,src⟩ :=
    budgets x (Mild.Pulse.Spatial.chargeUnit ε) (C*K) Rₘ T pt.le
  refine ⟨⟨Rₘ,C,K,D,w₀,R,P,P₀,N,Q,⟨r,d,a,i,b,pr⟩,⟨m,j,hc,hq,p,pm,pn,l,lq⟩,
    inc,?_,bx,src⟩⟩
  intro w hw
  filter_upwards [h w hw,eventually_ge_atTop w] with Λ e pl
  exact ⟨(b.trans_le hw).trans_le pl,pl,fun S hs => profile (e.2 S hs)⟩

variable (b : Family J x e K₀ T)

theorem Family.run (pt : 0 < T)
    (a : Profile J x e w Λ b.Rₘ b.C b.K b.D S) (hw : w ≤ Λ)
    (pw : 0 < w) (pl : 0 < Λ) (ql : b.Q < L) (fl : L ≤ F)
    (hi : Rel.Collision.A+7000 ≤ F) (k : MaxwellGroup.Kernel)
    (h : ∀ i, Measurable (rate i)) (pd : 0 < δ) :
    Nonempty (Run v pw pl e T pt.le b.P b.P₀ b.R b.N b.Q L
      (Sensors.radial _ b.box F hi) a.data.total k h δ) := by
  obtain ⟨le,lm,_,_,_,_,pn,pq,_⟩ := b.compatible
  exact start_run pt pq ql pn b.box fl hi
    (a.initial pw pl le lm (b.volume pl hw)) k h pd (b.source F hi)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
