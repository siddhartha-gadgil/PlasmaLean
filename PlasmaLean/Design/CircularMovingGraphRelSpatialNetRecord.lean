/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetHistory
public import PlasmaLean.Design.CircularMovingGraphRelPerturbScenarios

/-! # Signed transport on the measured records of each localized perturbation -/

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

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}

/-- The same physical history that met the gain and stability conditions
has these net particle and laboratory heat balances on all positive cuts. -/
theorem Record.net_report (rec : d.Record p o draw E₀ B₀ Z F r) (pf : 0 ≤ frac)
    (net : Net.OnPlan p r (frac/2) joules) :
    ∀ u ∈ Ioc (0:ℝ) 1, Net.Report (p.U u) r.input.state.signals (o.history r) u frac joules := by
  intro u hu
  obtain ⟨pn,_,hd,ht,e⟩ := net u hu
  obtain ⟨_,j,q⟩ := rec.budgets u hu
  exact Net.report (rec.readings.passed.recorded.meter u hu) j q pf pn hd ht e

/-- At this size every profile within the prescribed perturbation radius
uses the same observer for each declared electrical draw. The transport
limits are a fraction of each species' initial count and joules per initial electron. -/
def NetReadyFor (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (α : Fin 6 → ℝ) (e m z f frac joules δ Λ : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C : ℝ) (s : Sensors) (B : Set Space)
      (lo hi E₀ B₀ Z F tol : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ 0 < δ ∧ δ ≤ tol ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < m ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ dt : tol ≤ 1,
      d.CollarRecords x y ε P P₀ R N Q L s α B lo hi C Λ E₀ B₀ Z F tol dt d.markedCuts ∧
      ∀ (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
        (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        Net.OnPlan p r (frac/2) joules ∧
        ∀ (o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
          (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol))
          (draw : ℝ≥0), d.Record p o draw E₀ B₀ Z F r →
          ∀ u ∈ Ioc (0:ℝ) 1, Net.Report (p.U u) r.input.state.signals (o.history r) u frac joules

theorem NetReadyFor.ready {e m z f δ : ℝ}
    (h : d.NetReadyFor x y ε α e m z f frac joules δ Λ) :
    d.ReadyFor x y ε α e m z f δ Λ := by
  obtain ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,h,dt,r,_⟩ := h
  exact ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,h,dt,r⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
