/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonInterior

/-! # Selecting one set of deviation constants before the vessel scale -/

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

/-- The length-normalized tolerances on the kinetic witness can be
prescribed at reciprocal-length order. In particular a subsequent
comparison with material motion has constants independent of length. -/
theorem Unified.uniform_witnesses (h : Unified dev x y ε θ width ξ γ)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 < α i) :
    ∃ E B Z F : ℝ, 0 < E ∧ 0 < B ∧ 0 < Z ∧ 0 < F ∧
    ∀ minD : ℝ, ∀ η > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      let L := SI.light*Λ
      dev.Witnesses x y ε θ width ξ γ α Λ minD (E/L) (B/L) (Z/L) (F/L) η σ := by
  obtain ⟨B,_,_,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,w⟩ := h
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α pos).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  obtain ⟨_,_,_,_,_,_,_,go⟩ := test S (le_max_left _ _) sf
  obtain ⟨mask⟩ := body_mask dev
  obtain ⟨probe⟩ := sector_profile zero_lt_one
  obtain ⟨form⟩ := meridional_form dev
  refine ⟨|E₀|+1,|B₀|+1,|Z|+1,|F|+1,by positivity,by positivity,
    by positivity,by positivity,?_⟩
  intro minD η pη
  obtain ⟨_,σ,pσ,runs⟩ := (go η pη mask probe 0 form 1 zero_lt_one).exists
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨σ,pσ,?_⟩
  filter_upwards [scales.eventually (eventually_gt_atTop minD),runs 0] with Λ gt run
  obtain ⟨pl,q,_,A₀,i,j,p,marks,w,u₀,init,unperturbed,changed,_,live⟩ := run
  have small (a : ℝ) : a / (SI.light*Λ) < (|a|+1)/(SI.light*Λ) :=
    (div_lt_div_iff_of_pos_right (mul_pos light_pos pl)).mpr
      ((le_abs_self a).trans_lt (lt_add_one _))
  refine ⟨pl,gt,P,P₀,R,N,Q,L,C,Sensors.radial _ u S sf,A₀,i,j,E₀,B₀,Z,F,hc,hq,ql,
    small E₀,small B₀,small Z,small F,p,marks,B,lo,hi,q,w,u₀,init,unperturbed,changed,?_⟩
  intro amp w' lim data
  obtain ⟨r,same,_,⟨g,tr⟩,kin⟩ := live lim data.neutral
  obtain ⟨_,acc,_,_,_,gain,sys,_,logged,rec⟩ := kin g tr
  obtain ⟨v,m,n,k,prot,current,point,_⟩ := rec data
  refine ⟨v,?_,prot,current,point,?_,?_,?_⟩
  · rwa [m]
  · unfold SurveyLog
    rwa [m,n,k]
  · rwa [n]
  rwa [n]

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
