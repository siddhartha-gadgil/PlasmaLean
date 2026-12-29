/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteWhole
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteScan

/-! # The current scans and electromagnetic ceilings on the same pulse -/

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


open Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)

/-- Choose the field ceiling before dilation. Even after fixing
dilation and angular strengths one may require an arbitrarily small
fraction of the vessel to be exposed to any field change at any time. -/
def Controlled (ρ Bmax : ℝ) : Prop :=
  ∀ c ∈ Icc (52000:ℝ) 52002,
  ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
    Reacting x y pulsePermeability d.v d.H ∧
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧
      LaunchJumps x y (Gyro.epsVac/a^2) d.v d.H ∧
      ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ →
      ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
      ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
      ∀ draw : ℝ≥0, ∀ minD e η z f : ℝ, 0 < e → 0 < η → 0 < z → 0 < f →
        ∃ w : Sample d x y a α draw,
          Whole w ρ H h δ e Bmax η minD z f ∧ d.DiluteScan a w.run H h δ

theorem Pulses.controlled {ρ Bmax : ℝ} (p : 0 < Bmax) (u : Pulses d ρ Bmax) :
    Controlled d ρ Bmax := by
  intro c hc
  obtain ⟨x,y,hx,hy,r,j⟩ := u c hc
  refine ⟨x,y,hx,hy,r,?_⟩
  filter_upwards [j,d.launch_ceiling (half_pos p)] with a v cap
  obtain ⟨ha,l,H,pH,q⟩ := v
  refine ⟨ha,l,H,pH,?_⟩
  intro h ph δ pδ
  obtain ⟨A,pA,u⟩ := q h ph δ pδ
  refine ⟨A,pA,?_⟩
  intro α l draw D e η z f pe py pz pf
  obtain ⟨w,b⟩ := whole ha py pe p cap (u α l draw) D pz pf
  exact ⟨w,b,Device.dilute_scan (zero_lt_one.trans_le ha) ph.1 b.scan⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
