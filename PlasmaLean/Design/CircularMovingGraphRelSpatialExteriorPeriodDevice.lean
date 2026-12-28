/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceExperiment
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriod

/-! # Exterior circulation for the recorded operating experiment -/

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

open ExteriorPeriod

namespace Device

variable {tol : ℝ}

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}


variable {δ : ℝ} {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}

/-- A single geometrical band works for every choice of test and run.
Its width and scale threshold depend only on the reference device. -/
theorem exterior_family :
    ∃ δ, Strip d.v d.W d.o d.Ψ δ ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {c ε : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
        {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
        (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol),
        0 < ε → r.Undisturbed → Measurement r d.o d.Ψ δ := by
  obtain ⟨δ,h⟩ := strip_exists d.wall
  refine ⟨δ,h,?_⟩
  filter_upwards [h.eventually_clear d.wall.reg,eventually_gt_atTop 0] with Λ clear pl
  intro c ε x y P P₀ R N Q L C tol s rate r he u
  exact measurement h d.wall d.field_continuous d.outer u he pl clear

/-- Add exterior clearance to any existing operating criterion. All
collision coefficients, tolerances and sensors keep their original order
of choice, and the same observer and records are used. -/
theorem exterior_operating (h : Strip d.v d.W d.o d.Ψ δ)
    (op : d.Operating x y ε criterion) :
    d.Operating x y ε (fun Λ E U =>
      criterion Λ E U ∧ Clear d.v d.W d.o d.Ψ δ (SI.light*Λ)) := by
  obtain ⟨B,reg,sub,lo,hi,plo,lt,P,P₀,R,N,Q,sh,hc,hq,pa,p₀,pr,nn,pq,u,k⟩ := op
  refine ⟨B,reg,sub,lo,hi,plo,lt,P,P₀,R,N,Q,sh,hc,hq,pa,p₀,pr,nn,pq,u,?_⟩
  intro α ha
  filter_upwards [k α ha] with L a
  obtain ⟨ql,C,E₀,B₀,Z,F,pe,pb,pz,pf,obs⟩ := a
  refine ⟨ql,C,E₀,B₀,Z,F,pe,pb,pz,pf,?_⟩
  intro S ls hs
  filter_upwards [obs S ls hs,h.eventually_clear d.wall.reg] with Λ m clear
  obtain ⟨p,t,w,n,g,r,good,j⟩ := m
  exact ⟨p,t,w,n,g,r,⟨good,clear⟩,j⟩

/-- Apply the extra criterion using the original experiment theorem. -/
theorem exterior_experiment (h : Strip d.v d.W d.o d.Ψ δ)
    (op : d.Operating x y ε criterion) (ha : ∀ i, 0 ≤ α i)
    (draw : ℝ≥0) (minD : ℝ) {e b' z f : ℝ} (pe : 0 < e) (pb : 0 < b')
    (pz : 0 < z) (pf : 0 < f) :
    d.Experiment x y ε (fun Λ E U =>
      criterion Λ E U ∧ Clear d.v d.W d.o d.Ψ δ (SI.light*Λ))
      α draw minD e b' z f :=
  d.experiment (d.exterior_operating h op) ha draw minD pe pb pz pf

variable {d}

/-- In the preceding experiment the original record itself gives all
exterior loop readings. A new trajectory is unnecessary. -/
theorem Record.exterior
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0} (m : d.Record p o draw E₀ B₀ Z F r) (he : 0 < ε)
    (h : Strip d.v d.W d.o d.Ψ δ) (clear : Clear d.v d.W d.o d.Ψ δ (SI.light*Λ)) :
    Measurement r d.o d.Ψ δ :=
  measurement h d.wall d.field_continuous d.outer m.protected_core.undisturbed he
    m.protected_core.positive clear

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
