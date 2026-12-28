/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPopulation
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetScenarios

/-! # Signed transport, conduction and population on the same measured histories -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

variable {τ b c ε h η U δ Λ e m z f frac joules gap : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ}

/-- One observer for all allowed modulations, and a single history for
all the assertions. The comparison with another run is on these zones
at the same scale. It does not require matching the modulation. -/
def RecordedAt (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (α : Fin 6 → ℝ) (e m z f frac joules gap h η δ Λ : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C : ℝ) (s : Sensors) (B : Set Space)
      (lo hi E₀ B₀ Z F tol : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ 0 < δ ∧ δ ≤ tol ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < m ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ dt : tol ≤ 1,
      ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
        d.markedCuts Λ p.E p.U ∧
        ∀ draw : ℝ≥0, ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
          (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        ∀ noise : Perturb.Profile (Perturb.collar d.v Λ) tol,
        ∃ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
          r.run.Modulated noise dt ∧ d.Record p o draw E₀ B₀ Z F r ∧
          Net.OnPlan p r (frac/2) joules ∧
          (∀ u ∈ Ioc (0:ℝ) 1, Net.Report (p.U u) r.input.state.signals (o.history r) u frac joules) ∧
          Fraction d h η r ∧
          (∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
            |displacementMean r h t - displacementMean r h u| ≤ η * |linkedSI d ε Λ| * |u-t|) ∧
          ∀ r' : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
            ∀ t ∈ Icc (0:ℝ) 10, 0 < particlesAt r t ∧ particlesAt r t = particlesAt r' t ∧
              fractionGap r r' t < gap

theorem recorded_at (a : d.NetReadyFor x y ε α e m z f frac joules δ Λ)
    (pos : ∀ i, 0 ≤ α i) (design : RelativeDesign d h ε η Λ)
    (pop : PopulationAt d.v U Λ) (small : U/(SI.light*Λ) < gap) :
    RecordedAt d x y ε α e m z f frac joules gap h η δ Λ := by
  obtain ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,c,dt,r,net⟩ := a
  obtain ⟨_,_,_,p,marked,measure⟩ := r
  refine ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,a,b,g,c,dt,p,marked,?_⟩
  intro draw
  obtain ⟨o,profile⟩ := measure draw
  refine ⟨o,?_⟩
  intro noise
  obtain ⟨r,modulated,read⟩ := (profile noise).1
  obtain ⟨onPlan,report⟩ := net p r
  have sg := (SheetRun.cube_rates pos rfl L).2.2
  have cond := design.release sg r
  refine ⟨r,modulated,read,onPlan,report o draw read,cond,
    fun _ ht _ hu => cond.displacement ht hu,?_⟩
  intro r' t ht
  obtain ⟨p,q,b⟩ := pop r r' sg sg t ht
  exact ⟨p,q,b.trans_lt small⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
