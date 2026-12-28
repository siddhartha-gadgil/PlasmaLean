/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakObserved

/-! # Realizing the time-resolved tests at a prescribed kinetic radius -/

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

namespace Stability.Peak

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


open Spatial
open Column.Change.Kato

variable {P : Parameters} {P₀ R N Q L F U₀ X A : ℝ} {α : Fin 6 → ℝ}


/-- The angular scattering rates are strictly positive. The launch and
the entire perturbation range use the same momentum cutoff and the
same work budget, selected before the requested measurement errors. -/
theorem Preset.observe (j : Preset x y P P₀ N Q)
    (fit : Stability.Fits dev.v θ) (current : AllWidths dev ε width ξ γ)
    (he : 0 < ε) (active : ∀ i, 0 < α i)
    (ql : Q < L) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    {D : ℝ} (bd : TraceBound dev.v dev.H dev.i dev.o dev.Ψ D)
    (large : referenceCap (chargeUnit ε) P.A P₀ D 10 P ≤ L) (hr : 0 < R)
    (peak : Sections.PeakControl dev x y ε ξ P P₀ R N Q L
      (Sensors.radial _ j.radial F hi) (fun i s => α i/s^3) X)
    (avail : ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized dev.v dev.H x y (chargeUnit ε) 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ →
        Neutral (charges (chargeUnit ε)) amp w w' →
      ∃ u : CompleteRun dev.v dev.H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ j.radial F hi) (fun i s => α i/s^3) Λ amp, ∀ n, (u.run n).w = w')
    (minD : ℝ) {e b' z f η : ℝ} (pe : 0 < e) (pb : 0 < b') (pz : 0 < z)
    (pf : 0 < f) (pη : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop, dev.PresetWitnesses x y ε θ width ξ γ α
      P P₀ R N Q L (Sensors.radial _ j.radial F hi) Λ minD e b' z f η σ X
        (physical (chargeUnit ε) P₀ Q X) := by
  obtain ⟨a,ha⟩ := dev.inhabited
  have inner : (core dev.v.R dev.v.z).Nonempty :=
    ⟨a,dev.pair.inside (subset_closure (dev.pair.nest (subset_closure ha)))⟩
  have cfg := j.settings ql fl hi
  have pos := fun i => (active i).le
  have meas : ∀ i, Measurable (fun t : ℝ => α i/t^3) := by intro i; fun_prop
  have sg := (cube_rates pos rfl L).2.2
  have prep : Conduction.PlanarResponse.Opening.Prepared dev x y ε P P₀ R N Q D L j.radial F hi α :=
    ⟨he,hr,pos,ql,fl,bd,large,cfg,j.shared⟩
  obtain ⟨_,cap⟩ := dev.cap
  obtain ⟨B,mb,inside,d₀,D₀,pd,_,survey⟩ := surveys dev.wall
  obtain ⟨C,E₀,B₀,Z,F₁,_,_,_,_,marked⟩ := dev.uniform_marked he
    (show dev.Survey x y dev.markedCuts from dev.anchored_plans x y) pos ql j.radial j.hc j.hq
  obtain ⟨_,inst⟩ := instruments cap dev.wall dev.field_continuous ql meas
    (fun d => (cube_rates pos rfl d).2.2) P N j.radial he x y
  obtain ⟨σ,pσ,runs⟩ := avail
  obtain ⟨d₁,p₁,upper⟩ := current prep active
  obtain ⟨d₂,p₂,budget⟩ := peak
  obtain ⟨K,M,d₃,p₃,accurate⟩ := j.accuracy dev.wall cap dev.field_continuous
    inner (chargeUnit ε) pos ql fl hi pη
  obtain ⟨d₄,p₄,log⟩ := survey_log dev.sharp inner cap dev.wall dev.field_continuous
    cfg j.shared ql.le meas sg j.hn j.radial le_rfl fit mb inside pd D₀ ε C K M
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  refine ⟨min d₃ (min σ (min d₁ (min d₂ d₄))),
    ⟨lt_min p₃.1 (lt_min pσ.1 (lt_min p₁ (lt_min p₂ p₄))),(min_le_left ..).trans p₃.2⟩,?_⟩
  filter_upwards [scales.eventually (eventually_gt_atTop minD),small E₀ pe,small B₀ pb,
    small Z pz,small F₁ pf,runs,eventually_gt_atTop 0,survey,marked,inst,upper,budget,
    accurate,log,Sections.continuous_sections_eventually dev.cap he j.radial ql active]
    with Λ gt a b z f run pl q planΛ ins read bound acc logs instant
  obtain ⟨A₀,i,k,p,marks,mark⟩ := planΛ
  obtain ⟨w,u₀,init,go⟩ := run
  refine ⟨pl,gt,C,A₀,i,k,E₀,B₀,Z,F₁,j.hc,j.hq,ql,rfl,a,b,z,f,
    p,marks,B,d₀,D₀,q,w,u₀,init,nominal_launch init,
    fun _ h => changed_launch init inner pl h.1
      (h.2.trans ((min_le_left ..).trans (p₃.2.trans (by norm_num)))),?_⟩
  intro amp w' lim data
  have h := lim.2
  simp only [le_min_iff] at h
  obtain ⟨u,l⟩ := go ⟨lim.1,h.2.1⟩ data.neutral
  obtain ⟨g,tr⟩ := traces u j.radial dev.field_continuous sg
  obtain ⟨_,inst⟩ := ins u tr
  obtain ⟨r,run,cells,_⟩ := data.metered init l tr inst j.hc j.hq dev.wall
    dev.field_continuous sg pl j.radial cfg j.shared
  obtain ⟨v,er,ec,record⟩ := mark r
  have out := read amp ((abs_of_nonneg lim.1).trans_le h.2.2.1) C v
  obtain ⟨wk,supp,_⟩ := bound amp ⟨lim.1,h.2.2.2.1⟩ v
  obtain ⟨est,err,gain⟩ := acc (R:=R) ⟨lim.1,h.1⟩ v.run _ v.traces
  exact ⟨v,by rw [er,run]; exact l,wk,supp,record,out,(instant v).points he pl out,
    logs (R:=R) ⟨lim.1,h.2.2.2.2⟩ v est gain,err,gain⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
