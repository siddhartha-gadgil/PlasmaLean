/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroTested

/-! # A common observation with gross transport and a cyclotron test -/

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

variable {τ b c ρ σ h η U δ Λ e m z f frac joules gap : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ}

/-- The same observer, experiment and record witness all the conclusions,
including the conditional obstruction if the gross power were to escape. -/
def TestedAt (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ρ σ : ℝ) (α : Fin 6 → ℝ) (e m z f frac joules gap h η δ Λ : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C : ℝ) (s : Sensors) (B : Set Space)
      (lo hi E₀ B₀ Z F tol : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ 0 < δ ∧ δ ≤ tol ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < m ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ dt : tol ≤ 1,
      ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
        d.markedCuts Λ p.E p.U ∧
        ∀ draw : ℝ≥0, ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
          (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        ∀ noise : Perturb.Profile (Perturb.collar d.v Λ) tol,
        ∃ r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
          r.run.Modulated noise dt ∧ d.Record p o draw E₀ B₀ Z F r ∧
          Net.OnPlan p r (frac/2) joules ∧
          (∀ u ∈ Ioc (0:ℝ) 1, Net.Report (p.U u) r.input.state.signals (o.history r) u frac joules) ∧
          Fraction d h η r ∧ d.Tested r ρ σ η frac joules ∧
          (∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
            |displacementMean r h t - displacementMean r h u| ≤ η * |linkedSI d Gyro.epsVac Λ| * |u-t|) ∧
          ∀ r' : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
            ∀ t ∈ Icc (0:ℝ) 10, 0 < particlesAt r t ∧ particlesAt r t = particlesAt r' t ∧
              fractionGap r r' t < gap

theorem RecordedAt.tested {κ : ℝ≥0}
    (a : RecordedAt d x y Gyro.epsVac α e m z f frac joules gap h η δ Λ)
    (u : MagneticBall d ρ Λ) (tube : MagneticTube d σ Λ)
    (pt : 0 < τ) (pη : 0 < η) (large : threshold τ Gyro.epsVac η h ρ κ < d.l)
    (target : 2 < magneticUnit Gyro.epsVac * (d.l/2))
    (g : d.GrossSize x frac joules Λ) (ex : d.ExitSize frac Λ) :
    TestedAt d x y ρ σ α e m z f frac joules gap h η δ Λ := by
  obtain ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,h₁,h₂,h₃,h₄,dt,p,marked,get⟩ := a
  refine ⟨P,P₀,R,N,Q,L,C,s,B,lo,hi,E₀,B₀,Z,F,tol,hc,hq,ql,i,j,h₁,h₂,h₃,h₄,dt,p,marked,?_⟩
  intro draw
  obtain ⟨o,obs⟩ := get draw
  refine ⟨o,?_⟩
  intro noise
  obtain ⟨r,m,rec,onPlan,report,cond,rest⟩ := obs noise
  exact ⟨r,m,rec,onPlan,report,cond,rec.tested u tube pt pη large target g ex,rest⟩
end Conduction

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
