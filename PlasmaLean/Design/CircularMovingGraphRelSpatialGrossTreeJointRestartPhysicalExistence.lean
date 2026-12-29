/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalSample

/-! # A controlled physical pulse together with its measured fast-helium law -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Dilute

open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Kinetic Kinetic.Joint Restart.Dilated

variable {τ b c a : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

set_option synthInstance.maxSize 256

open Fields.QSRank

/-- The strength thresholds already supply the required signs. Every
subsequently selected metered sample retains its own helium law, so
the scan and ceiling estimates apply on exactly the same pulse. -/
theorem controlled_helium (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) (M : ℝ) :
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
            d.DiluteScan a w.run H h δ ∧ w.Helium := by
  obtain ⟨d,ρ,l,p,g,v⟩ := pulses τ b pt pb M
  refine ⟨d,ρ,l,p,g,?_⟩
  intro Bmax e c b
  obtain ⟨x,y,hx,hy,b,j⟩ := Pulses.controlled d e (v Bmax e) c b
  refine ⟨x,y,hx,hy,b,?_⟩
  filter_upwards [j] with a w
  obtain ⟨ha,r,H,hH,k⟩ := w
  refine ⟨ha,r,H,hH,?_⟩
  intro h ph δ pδ
  obtain ⟨A,hA,l⟩ := k h ph δ pδ
  refine ⟨A,hA,?_⟩
  intro α m draw minD e η z f pe pη pz pf
  obtain ⟨w,w₁,w₂⟩ := l α m draw minD e η z f pe pη pz pf
  exact ⟨w,w₁,w₂,w.helium (zero_lt_one.trans_le ha) (fun i => (hA i).le.trans (m i))⟩

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
