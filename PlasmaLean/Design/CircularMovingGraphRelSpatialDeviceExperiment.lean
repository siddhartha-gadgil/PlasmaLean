/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceOperating

/-! # A measured run meeting any positive tolerances at a sufficiently large scale -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}
    {B : Set Space} {lo hi : ℝ}

/-- A realized experiment, including the final observer and an actual
protected representative. Four independent tolerances are supplied in the
units of the corresponding squared field, stress and weak force estimates. -/
def Experiment (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) (α : Fin 6 → ℝ)
    (draw : ℝ≥0) (minD e b' z f : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C Λ : ℝ) (s : Sensors) (B : Set Space) (lo hi E₀ B₀ Z F : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ minD < SI.light*Λ ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < b' ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ, criterion Λ p.E p.U ∧
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∃ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ, d.Record p o draw E₀ B₀ Z F r

theorem experiment (op : d.Operating x y ε criterion) {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i)
    (draw : ℝ≥0) (minD : ℝ) {e b' z f : ℝ} (pe : 0 < e) (pb : 0 < b')
    (pz : 0 < z) (pf : 0 < f) : d.Experiment x y ε criterion α draw minD e b' z f := by
  obtain ⟨B,_,_,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,w⟩ := op
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α ha).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  obtain ⟨Λ,gt,a,b,z,f,h⟩ := ((scales.eventually (eventually_gt_atTop minD)).and
    ((small E₀ pe).and ((small B₀ pb).and ((small Z pz).and
      ((small F pf).and (test S (le_max_left _ _) sf)))))).exists
  obtain ⟨_,_,_,⟨r⟩,_,p,good,k⟩ := h
  obtain ⟨o,rec⟩ := k draw
  obtain ⟨r',_,_,q⟩ := rec r
  exact ⟨P,P₀,R,N,Q,L,C,Λ,Sensors.radial _ u S sf,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,gt,a,b,z,f,
    p,good,o,r',q⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
