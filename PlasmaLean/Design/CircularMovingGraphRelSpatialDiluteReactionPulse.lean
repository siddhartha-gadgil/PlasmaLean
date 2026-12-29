/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSample
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence

/-! # A joint physical pulse with six kinetic equations, measurements and helium histories -/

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

variable {τ b c a ρ H h δ e Bmax η minD Z F : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}


open Bath.Burn.Rel.Einstein ReactionLaw

def Sample.Physical (w : Sample d x y a α draw) : Prop :=
    let k := a^2
    let f := distribution k w.run.cells
    let U := DiluteMaxwell.vessel a w.Λ d.W
    DiluteMaxwell.Equations a w.run ∧
    Six U k d.a.p w.P f (DiluteMaxwell.electric a w.run)
      (DiluteMaxwell.magnetic a w.run) α ∧
    readings k d.a.p w.P f = ReactionLaw.power k w.run.input.powers

/-- The choices of angular rates in this theorem are made after the
dilution factor is fixed. The controller and helium transfer frequency
in the measured system scale as specified by ReactionLaw.law. -/
theorem controlled_six (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) (M : ℝ) :
    ∃ (d : Device τ b) (ρ : ℝ), M < d.l ∧ 0 < ρ ∧ d.Ideal ∧
    ∀ Bmax : ℝ, 0 < Bmax → ∀ c ∈ Icc (52000:ℝ) 52002,
    ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧
      ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧
        LaunchJumps x y (Gyro.epsVac/a^2) d.v d.H ∧
        ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ →
        ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
        ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
        ∀ draw : ℝ≥0, ∀ minD e η z f : ℝ, 0 < e → 0 < η → 0 < z → 0 < f →
          ∃ w : Sample d x y a α draw, Whole w ρ H h δ e Bmax η minD z f ∧
            d.DiluteScan a w.run H h δ ∧ w.Helium ∧ w.Physical := by
  obtain ⟨d,ρ,l,p,g,v⟩ := controlled_helium τ b pt pb M
  refine ⟨d,ρ,l,p,g,?_⟩
  intro Bmax e c b
  obtain ⟨x,y,hx,hy,b,j⟩ := v Bmax e c b
  refine ⟨x,y,hx,hy,b,?_⟩
  filter_upwards [j] with a w
  obtain ⟨ha,r,H,hH,k⟩ := w
  refine ⟨ha,r,H,hH,?_⟩
  intro h ph δ pδ
  obtain ⟨A,hA,l⟩ := k h ph δ pδ
  refine ⟨A,hA,?_⟩
  intro α m draw minD e η z f pe pη pz pf
  obtain ⟨w,w₁,w₂,w₃⟩ := l α m draw minD e η z f pe pη pz pf
  exact ⟨w,w₁,w₂,w₃,w₁.six (fun i => (hA i).le.trans (m i))⟩

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
