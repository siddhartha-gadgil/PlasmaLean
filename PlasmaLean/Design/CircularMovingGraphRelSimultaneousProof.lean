/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSimultaneousReport

/-! # The survey and current witnesses coincide throughout the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays


open Pulse SheetRun Cuts PhaseData Contract Rel.Transfer
open Conduction Conduction.PlanarResponse.Opening MeteredRun

namespace Stability

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


open Spatial
open Column.Change.Kato

theorem SurveyPerformance.combined
    (surveys : SurveyPerformance x y dev.v dev.H dev.W ε θ dev.sharp)
    (he : 0 < ε) (current : AllWidths dev ε width ξ γ) :
    Combined dev x y ε θ width ξ γ := by
  obtain ⟨z,hz⟩ := dev.inhabited
  have inner : (core dev.v.R dev.v.z).Nonempty :=
    ⟨z,dev.pair.inside (subset_closure (dev.pair.nest (subset_closure hz)))⟩
  obtain ⟨D',bd⟩ := SheetRun.trace_bound dev.wall
  obtain ⟨B,mb,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,sh,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := surveys
  refine ⟨B,mb,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,sh,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α active
  have pos := fun i => (active i).le
  filter_upwards [r α pos,eventually_ge_atTop
    (referenceCap (chargeUnit ε) P.A P₀ D' 10 P)] with L hL large
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨D,K,M,F₀,pD,pK,pM,g⟩ := hL F fl hi
  have cfg : Settings (Sensors.radial _ d F hi) P P.A P₀ L c :=
    ⟨hc,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  have prep : Conduction.PlanarResponse.Opening.Prepared dev x y ε P P₀ R N Q D' L d F hi α :=
    ⟨he,hr,pos,ql,fl,bd,large,cfg,sh⟩
  obtain ⟨d₁,p₁,upper⟩ := current prep active
  refine ⟨D,K,M,F₀,pD,pK,pM,?_⟩
  intro η pe m ρ p φ a δ pp
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  filter_upwards [prep.signals m p φ a pp] with T good
  obtain ⟨d₂,p₂,lower⟩ := good
  refine ⟨min σ (min d₁ d₂),⟨lt_min pσ.1 (lt_min p₁ p₂),(min_le_left ..).trans pσ.2⟩,?_⟩
  intro A
  filter_upwards [hσ A,upper,lower,eventually_gt_atTop 0] with Λ surv hiL loL pl
  obtain ⟨q,plan,w,u₀,init,go⟩ := surv
  have tiny : min σ (min d₁ d₂) ≤ 1 := (min_le_left ..).trans (pσ.2.trans (by norm_num))
  refine ⟨pl,q,plan,w,u₀,init,nominal_launch init,fun _ h => changed_launch init inner pl h.1 (h.2.trans tiny),
    fun _ _ b db => collar_launch init b db,?_⟩
  intro amp w' ha hw
  have small := le_min_iff.mp ha.2
  obtain ⟨r,l,pair,t,k⟩ := go ⟨ha.1,small.1⟩ hw
  refine ⟨r,l,pair,t,?_⟩
  intro f tr
  obtain ⟨est,err,energy,count,heat,gain,sys,j,k⟩ := k f tr
  refine ⟨est,err,energy,count,heat,gain,sys,j,?_,k⟩
  intro localData
  obtain ⟨v,run,cells,system⟩ := localData.metered init l tr j hc hq dev.wall
    dev.field_continuous (cube_rates pos rfl L).2.2 pl d cfg sh
  have h : |amp| ≤ min d₁ d₂ := (abs_of_nonneg ha.1).trans_le small.2
  exact ⟨v,run,cells,system,hiL amp (le_min_iff.mp h).1 F₀ v,loL amp (le_min_iff.mp h).2 F₀ v⟩

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
