/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCells

/-! # Ten seconds of self-consistent evolution from the smoothed device launch -/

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

/-- The choice of squared-jump extensions is free at this step. This
allows the same pair to be used for a separate stress construction. -/
theorem family_of_gaps (J : Gaps u) (x : Zone v.a c 1)
    (pe : 0 < e) (pt : 0 < T) (K₀ : ℝ) :
    Nonempty (Family J x e K₀ T) := by
  obtain ⟨R,pr,inc⟩ := radius v
  obtain ⟨w₀,Rₘ,C,K,D,b,r,d,a,i,h⟩ := J.realize_device x pe K₀
  obtain ⟨P,P₀,N,Q,m,j,hc,hq,p,pm,pn,l,lq,bx,src⟩ :=
    budgets x e (C*K) Rₘ T pt.le
  refine ⟨⟨Rₘ,C,K,D,w₀,R,P,P₀,N,Q,⟨r,d,a,i,b,pr⟩,⟨m,j,hc,hq,p,pm,pn,l,lq⟩,
    inc,?_,bx,src⟩⟩
  intro w hw
  filter_upwards [h w hw,eventually_ge_atTop w] with Λ j pl
  exact ⟨(b.trans_le hw).trans_le pl,pl,fun S hs => profile (j S hs)⟩

/-- At fixed angular coefficients the momentum gate precedes both
length scales. No additional planar evolution is used for smooth layers.
The estimate on the launch stress suffices for the dynamics. No
divergence condition or derivative bound on that stress is needed. -/
theorem Family.ten_seconds (a : Family J x e K₀ 10)
    (pe : 0 < e) {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    ∃ L₀ > a.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      a.Evolves (by norm_num) L F hi (fun i t => α i/t^3) := by
  obtain ⟨L₀,h,g⟩ := a.continuation (by norm_num) ha
  exact ⟨L₀,h,fun L hl F hf hi => g L hl F hf hi (a.limits pe (h.le.trans hl) hi)⟩

/-- On every device, for the physical charge and a fixed relative
allowance, every admissible correction has a full weak evolution.
Zero correction is included explicitly to exhibit nonemptiness. -/
theorem device_ten_seconds (J : Gaps u) (x : Zone v.a c 1)
    (pe : 0 < ε) (pk : 0 ≤ K₀)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    let e := Mild.Pulse.Spatial.chargeUnit ε
    ∃ (a : Family J x e K₀ 10) (L F : ℝ) (hi : Rel.Collision.A+7000 ≤ F),
    a.Q < L ∧ L ≤ F ∧
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
      ∃ pw : 0 < w, ∃ pl : 0 < Λ, Correction J (w/Λ) K₀ 0 ∧
      ∀ S, Correction J (w/Λ) K₀ S →
      Nonempty (Profile J x e w Λ a.Rₘ a.C a.K a.D S) ∧
      ∀ b : Profile J x e w Λ a.Rₘ a.C a.K a.D S,
      Nonempty (Solution v pw pl e 10 (by norm_num) a.P a.P₀ a.R a.N a.Q L
        (Sensors.radial _ a.box F hi) (fun i t => α i/t^3) b.data.total 10) := by
  intro e
  have p : 0 < e := Mild.Pulse.Spatial.charge_pos pe
  obtain ⟨a⟩ := family_of_gaps J x p (by norm_num : (0:ℝ) < 10) K₀
  obtain ⟨L,ql,h⟩ := a.ten_seconds p ha
  let F := max L (Rel.Collision.A+7000)
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right _ _
  have fl : L ≤ F := le_max_left _ _
  refine ⟨a,L,F,hi,ql,fl,?_⟩
  filter_upwards [h L le_rfl F fl hi] with w hw
  filter_upwards [hw] with Λ j
  obtain ⟨pw,pl,f⟩ := j
  exact ⟨pw,pl,Correction.zero J (div_pos pw pl).le pk,f⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
