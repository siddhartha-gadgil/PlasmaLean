/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRealized

/-! # Selecting a pulse with uniform momentum support -/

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

open Peak

theorem Unified.supported {U₀ : ℝ} (full : CompleteWall dev.a pulsePermeability β dev.v dev.H)
    (j : Jump dev.v dev.H dev.i dev.o dev.Ψ U₀)
    (h : Unified dev x y ε θ width ξ γ)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 < α i)
    : ∃ X ≥ 0, ∃ A > 0, ∀ minD minL e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      dev.SupportedWitnesses x y ε θ width ξ γ α Λ minD minL e b' z f η σ X A := by
  obtain ⟨B,_,_,lo,hi,_,_,P,P₀,R,N,Q,sh,hc,hq,_,hp,_,hn,hQ,u,w⟩ := h
  obtain ⟨D,⟨win⟩⟩ := Sections.universal_winding dev full j
  have pos' := fun i => (pos i).le
  obtain ⟨X,px,work⟩ := Sections.price ε pos' hq hQ hn j.nonneg
  refine ⟨X,px,physical (chargeUnit ε) P₀ Q X,?_,?_⟩
  · unfold Peak.physical
    positivity
  intro minD minL e b' z f η pe pb pz pf pη
  obtain ⟨L,⟨⟨⟨ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩,gtL⟩,al⟩,dl⟩ :=
    ((((w α pos).and (eventually_gt_atTop minL)).and
      (eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ Q U₀))).and
      (eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D 10 P))).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  obtain ⟨_,_,_,_,_,_,_,go⟩ := test S (le_max_left _ _) sf
  obtain ⟨σ₂,p₂,works⟩ := work.complete win sh hc ql al dl u (le_max_left L _) sf
    (by norm_num) R (by intro i; fun_prop)
  obtain ⟨mask⟩ := body_mask dev
  obtain ⟨probe⟩ := sector_profile zero_lt_one
  obtain ⟨form⟩ := meridional_form dev
  obtain ⟨_,σ,pσ,runs⟩ := (go η pη mask probe 0 form 1 zero_lt_one).exists
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  refine ⟨min σ σ₂,⟨lt_min pσ.1 p₂,(min_le_left ..).trans pσ.2⟩,?_⟩
  filter_upwards [scales.eventually (eventually_gt_atTop minD),
    small E₀ pe,small B₀ pb,small Z pz,small F pf,runs 0,works] with Λ gt a b z f run budget
  obtain ⟨pl,q,_,A₀,i,j,p,marks,w,u₀,init,unperturbed,changed,_,live⟩ := run
  refine ⟨pl,gt,P,P₀,R,N,Q,L,C,Sensors.radial _ u S sf,A₀,i,j,E₀,B₀,Z,F,hc,hq,ql,gtL,rfl,a,b,z,f,
    p,marks,B,lo,hi,q,w,u₀,init,unperturbed,
    fun _ i => changed _ ⟨i.1,i.2.trans (min_le_left ..)⟩,?_⟩
  intro amp w' lim data
  obtain ⟨r,same,_,⟨g,tr⟩,kin⟩ := live ⟨lim.1,lim.2.trans (min_le_left ..)⟩ data.neutral
  obtain ⟨_,acc,_,_,_,gain,sys,_,logged,rec⟩ := kin g tr
  obtain ⟨v,m,n,k,prot,current,point,_⟩ := rec data
  have k' := budget amp ⟨lim.1,lim.2.trans (min_le_right ..)⟩ v.run
  refine ⟨v,?_,k',fun _ ht => k'.closed win.cont (cube_rates pos' rfl L).2.2 v.traces ht,prot,current,point,?_,?_,?_⟩
  · rwa [m]
  · unfold SurveyLog
    rwa [m,n,k]
  · rwa [n]
  rwa [n]

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
