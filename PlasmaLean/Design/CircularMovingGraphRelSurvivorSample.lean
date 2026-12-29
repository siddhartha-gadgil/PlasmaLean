/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalSample
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorWindow

/-! # Simultaneous controller and burn bounds on the same metered ten-second sample -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c : ℝ} (d : Device τ b)
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}

/-- The four accuracy requests and the six scattering constants
precede the dilation threshold. At every sufficiently large dilation
and each nonnegative draw, the selected run also satisfies the full
controller theorem and the burn bounds with the same constant β. The reference permittivity is the physical
vacuum value here, without a density dilation. -/
theorem burn_sample (op : d.Operating x y Gyro.epsVac d.markedCuts)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i)
    {e m z f : ℝ} (pe : 0 < e) (pm : 0 < m) (pz : 0 < z) (pf : 0 < f) :
    ∃ β ≥ 0, ∀ᶠ Λ in atTop, ∀ draw : ℝ≥0, ∃ w : Dilute.Sample d x y 1 α draw,
      w.Λ = Λ ∧ Energy w.run ∧ BurnWindow w.run β ∧
      w.E₀ / (SI.light*w.Λ) < e ∧ w.B₀ / (SI.light*w.Λ) < m ∧
      w.Z / (SI.light*w.Λ) < z ∧ w.F / (SI.light*w.Λ) < f := by
  have op' : d.Operating x y (Gyro.epsVac/1^2) d.markedCuts := by simpa using op
  obtain ⟨B,_,_,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,w⟩ := op'
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α ha).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg := (SheetRun.cube_rates ha (show rate = _ from rfl) L).2.2
  have good := energy_pulse (x:=x) (y:=y) (d:=d) (ε:=Gyro.epsVac/1^2) (tol:=0)
    (P:=P) (P₀:=P₀) (R:=R) (N:=N) (s:=Sensors.radial _ u S sf) (C:=C)
    hc hq ql meas sg
  obtain ⟨β,βp,tracked⟩ := measured_window (x:=x) (y:=y) (d:=d)
    (ε:=Gyro.epsVac/1^2) (tol:=0) (P:=P) (P₀:=P₀) (R:=R) (N:=N) (Q:=Q) (L:=L)
    (s:=Sensors.radial _ u S sf) (C:=C) (rate:=rate) hc hq
  refine ⟨β,βp,?_⟩
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  filter_upwards [test S (le_max_left _ _) sf,good,tracked,small E₀ pe,small B₀ pm,small Z pz,small F pf]
    with Λ h en tr j k l g draw
  obtain ⟨_,_,_,⟨r⟩,_,p,marks,obs⟩ := h
  obtain ⟨o,rec⟩ := obs draw
  obtain ⟨r',_,_,q⟩ := rec r
  exact ⟨⟨P,P₀,R,N,Q,L,C,Λ,Sensors.radial _ u S sf,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,
    p,marks,o,r',q⟩,rfl,en r',tr r',j,k,l,g⟩

theorem burn_ten_seconds (h : c ∈ Icc (52000:ℝ) 52002) :
    ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
    Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ e m z f : ℝ,
    0 < e → 0 < m → 0 < z → 0 < f →
    ∃ β ≥ 0, ∀ᶠ Λ in atTop, ∀ draw : ℝ≥0, ∃ w : Dilute.Sample d x y 1 α draw,
      w.Λ = Λ ∧ Energy w.run ∧ BurnWindow w.run β ∧
      w.E₀ / (SI.light*w.Λ) < e ∧ w.B₀ / (SI.light*w.Λ) < m ∧
      w.Z / (SI.light*w.Λ) < z ∧ w.F / (SI.light*w.Λ) < f := by
  obtain ⟨x,y,hx,hy,q,k⟩ := d.ten_seconds.2 c h
  obtain ⟨j,op,_⟩ := k _ Gyro.eps_pos
  exact ⟨x,y,hx,hy,q,j,fun _ ha _ _ _ _ pe pm pz pf => burn_sample d op ha pe pm pz pf⟩

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
