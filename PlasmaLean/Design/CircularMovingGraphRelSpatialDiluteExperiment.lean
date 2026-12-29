/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoupled
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteExistence

/-! # A common measured run at vacuum permittivity -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute




open Relaxation Relaxation.Aperture Conduction

variable {τ b c a ρ Bmax : ℝ} (d : Device τ b)

/-- The observer, reaction, launch, time history and reading are all
witnessed on a single trajectory. -/
def Experiment (a ρ Bmax H h ξ : ℝ) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) (α : Fin 6 → ℝ)
    (draw : ℝ≥0) (minD e b' z f : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C Λ : ℝ) (s : Sensors) (B : Set Space) (lo hi E₀ B₀ Z F : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ minD < SI.light*Λ ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < b' ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ, criterion Λ p.E p.U ∧
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∃ r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ, d.Record p o draw E₀ B₀ Z F r ∧
      Scan r H h ξ ∧ Coupled a ρ Bmax p r (o.history r)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}
    {H h ξ : ℝ} {α : Fin 6 → ℝ} {draw : ℝ≥0} {minD e m z f : ℝ}

theorem Observed.experiment (ha : 1 ≤ a)
    (u : Observed d a ρ Bmax H h ξ x y criterion α draw minD e m z f) :
    Experiment d a ρ Bmax H h ξ x y criterion α draw minD e m z f := by
  obtain ⟨P,P₀,R,N,Q,L,C,Λ,s,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,gt,xs,b,z,f,p,good,o,r,q,scan,j⟩ := u
  exact ⟨P,P₀,R,N,Q,L,C,Λ,s,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,gt,xs,b,z,f,
    p,good,o,r,q,scan,coupled q ha j⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
