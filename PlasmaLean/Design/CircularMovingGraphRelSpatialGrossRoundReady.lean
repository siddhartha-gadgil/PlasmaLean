/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundRecord

/-! # A single observer with prescribed spherical labels and operating tolerances -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)
variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {q : Space} {w₀ : ℝ}

/-- The same run and observer see both marked tori and the whole prescribed
radial schedule. The all-cut signed transport test is retained. -/
def RoundReadyFor (d : Device τ b) (q : Space) (w₀ : ℝ) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (α : Fin 6 → ℝ) (e m z f frac joules δ Λ : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C : ℝ) (s : Sensors) (B : Set Space)
      (lo hi E₀ B₀ Z F tol : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ 0 < δ ∧ δ ≤ tol ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < m ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ dt : tol ≤ 1,
      d.CollarRecords x y ε P P₀ R N Q L s α B lo hi C Λ E₀ B₀ Z F tol dt (d.RoundMarkers q w₀) ∧
      ∀ (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
        (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        Net.OnPlan p r (frac/2) joules ∧
        ∀ (o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
          (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol))
          (draw : ℝ≥0), d.Record p o draw E₀ B₀ Z F r →
          ∀ u ∈ Ioc (0:ℝ) 1, Net.Report (p.U u) r.input.state.signals (o.history r) u frac joules

theorem RoundReadyFor.net {α : Fin 6 → ℝ} {e m z f frac joules δ Λ : ℝ}
    (h : d.RoundReadyFor q w₀ x y ε α e m z f frac joules δ Λ) :
    d.NetReadyFor x y ε α e m z f frac joules δ Λ := by
  obtain ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,h,dt,r,u⟩ := h
  obtain ⟨pl,k,sep,p,m,hp⟩ := r
  exact ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,h,dt,
    ⟨pl,k,sep,p,m.1,hp⟩,u⟩

theorem round_ready_for (op : d.RobustOperation x y ε (d.RoundMarkers q w₀))
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i)
    {e m z f : ℝ} (pe : 0 < e) (pm : 0 < m) (pz : 0 < z) (pf : 0 < f)
    {frac joules : ℝ} (pn : 0 < frac) (pj : 0 < joules) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
      d.RoundReadyFor q w₀ x y ε α e m z f frac joules δ Λ := by
  obtain ⟨B,reg,ba,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,w⟩ := op
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α ha).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  obtain ⟨tol,pt,dt,trial⟩ := test S (le_max_left _ _) sf
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  have net := d.net_small reg ba ql ha P N ε C (half_pos pn) pj
  filter_upwards [Ioc_mem_nhdsGT pt] with δ hδ
  filter_upwards [small E₀ pe,small B₀ pm,small Z pz,small F pf,trial,net] with Λ a b g h r j
  refine ⟨P,P₀,R,N,Q,L,C,Sensors.radial _ u S sf,B,lo,hi,E₀,B₀,Z,F,tol,
    hc,hq,ql,hδ.1,hδ.2,a,b,g,h,dt,r,?_⟩
  intro p z'
  exact ⟨j p z',fun _ _ rec => rec.net_report pn.le (j p z')⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
