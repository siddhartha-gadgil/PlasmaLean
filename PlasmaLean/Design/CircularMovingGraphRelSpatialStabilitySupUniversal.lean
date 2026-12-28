/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupUnrestricted

/-! # One neutral pulse works for all preassigned survey plans -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


theorem Controlled.unrestricted {ε θ C : ℝ} {ha : a.Sharp} (j : Controlled x y v H W ε θ ha)
    (inner : (core v.R v.z).Nonempty) (bd : LaunchCap.Bounds v H C)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) : Unrestricted x y v H W ε θ ha := by
  obtain ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := j
  refine ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨D,K,M,F₀,pD,pK,pM,g⟩ := hL F fl hi
  have cfg : Settings (Sensors.radial _ d F hi) P P.A P₀ L P.c :=
    ⟨rfl,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  rw [hc] at cfg
  obtain ⟨σ',pσ',hσ'⟩ := latitude (W:=W) bd cfg c (Spatial.chargeUnit ε) N F₀ D₀
    pD inner d ch m inside pd
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨D,K,M,F₀,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨σ,pσ,hσ⟩ := g η pe

  obtain ⟨γ,hγ⟩ := allowance F₀
  obtain ⟨σ₂,pσ₂,hσ₂⟩ := unit_estimate (a:=a) (v:=v) (W:=W) (B:=B) (d:=d₀) (D:=D₀) L D
    (show 0 < γ/4 by linarith only [hγ.pos])
  have sg := (cube_rates pos (rate:=fun i s => α i/s^3) rfl L).2.2
  have meas : ∀ i, Measurable (fun s : ℝ => α i/s^3) := by intro i; fun_prop
  obtain ⟨σ₃,pσ₃,hσ₃⟩ := center_control bd wall ch cfg c ql.le meas sg hn
    (Spatial.chargeUnit ε) hγ.pos
  refine ⟨min (min σ (min σ' σ₂)) σ₃,
    ⟨lt_min (lt_min pσ.1 (lt_min pσ' pσ₂)) pσ₃,
      (min_le_left ..).trans ((min_le_left ..).trans pσ.2)⟩,?_⟩
  intro A
  filter_upwards [hσ,hσ',eventually_gt_atTop 0,scale.eventually (eventually_ge_atTop 1),
    planning (W:=W) (d:=d₀) (D:=D₀) m inside inner A,clear_buffer m inside,
    fits_resolution inner,hσ₃] with Λ hΛ verified pl p plan clear fit center
  obtain ⟨⟨q⟩,w,u₀,init,r⟩ := hΛ
  obtain ⟨q',sweep,_⟩ := q.reswept p m inside
  refine ⟨⟨q',sweep⟩,fun q sw => plan sw,w,u₀,init,?_⟩
  intro amp w' h₀ hw
  have h₁ : amp ∈ Icc 0 (min σ (min σ' σ₂)) := ⟨h₀.1,h₀.2.trans (min_le_left ..)⟩
  have h₃ : amp ∈ Icc 0 σ₃ := ⟨h₀.1,h₀.2.trans (min_le_right ..)⟩
  obtain ⟨u,l,pair,t,k⟩ := r ⟨h₁.1,h₁.2.trans (min_le_left ..)⟩ hw
  refine ⟨u,l,pair,t,?_⟩
  intro f tr
  obtain ⟨est,err,energy,count,heat,gain,σ,j,k⟩ := k f tr
  refine ⟨est,err,energy,count,heat,gain,σ,j,?_⟩
  intro q' plant safe
  obtain ⟨l',record,budget⟩ := k q' plant safe
  refine ⟨l',record,budget,?_⟩
  intro q b sw planned
  have loc (z : Space) (hz : z ∈ q.Z (resolutionCut Λ)) :
      Dilation.back SI.light z ∈ Dilation.back Λ ⁻¹' B := by
    rw [← mem_preimage,CompleteRun.scale_preimage]
    exact q.buffer p fit hz
  have mid : b ∈ Dilation.back Λ ⁻¹' B := by
    simpa only [Dilation.back,inv_smul_smul₀ Spatial.light_pos.ne'] using loc _ planned.inside
  obtain ⟨hit,i,o⟩ := clear _ mid
  have sm := est.small tr pl q le_rfl
  have sm₁ := h₁.2.trans (min_le_right ..)
  obtain ⟨_,z⟩ := verified u tr sg ⟨h₁.1,sm₁.trans (min_le_left ..)⟩ pair sw
    (fun t ht => (sm t ht).1)
  have small : amp ≤ 0.021 := h₁.2.trans
    ((min_le_left ..).trans (pσ.2.trans (by norm_num)))
  have point := center u tr pl h₃ hit i o
  refine planned.performance_of_center z hγ ?_ point sm j.thermal ha j.uniform.count
    small record.toObserved budget.powers
  refine hσ₂ ⟨h₁.1,sm₁.trans (min_le_right ..)⟩
    (fun _ _ => tr.meas.comp_measurable (measurable_const.prodMk measurable_id)) ?_
  intro z hz
  obtain ⟨h,a,b⟩ := clear _ (loc z hz)
  exact ⟨h,a,((pair _ a b).1 h |>.resolved (cfg.ref c.inner le_rfl) d ch sg tr).cells⟩

end Stability

/-- The entire neutral relative launch class on a single ten-second device.
The all-cut statements hold on every planned survey without any dependence
of the plan on the perturbed launch, time, instruments or plant. -/
theorem ten_second_neutral_unrestricted (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ ∀ η : ℝ, 0 < η →
      ∃ θ ∈ Ioc (0:ℝ) η, Stability.Fits d.v θ ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.Unrestricted x y d.v d.H d.W ε θ d.sharp := by
  obtain ⟨d,h,j⟩ := ten_second_neutral_transport τ b pt pb
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,bd⟩ := d.cap
  refine ⟨d,h,?_⟩
  intro η p
  obtain ⟨θ,l,f,k⟩ := j η p
  exact ⟨θ,l,f,fun {_} x y ε he =>
    (k x y ε he).unrestricted m bd d.wall d.field_continuous⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
