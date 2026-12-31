/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullLimits

/-! # Vanishing charged ash source at every finite exposure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
open Rel.Transfer Rel.Kernel.Local.Reaction

theorem absent (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) (z : Species.Phase)
    (u : ¬z.2.1 < 3) : state d A z = 0 :=
  Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _
    (Mixed.piece_vanish (x:=x) (e:=chargeUnit ε) (J.state w Λ (S (w/Λ))) z.2.1 u z.1 z.2.2 k)

theorem finite_ash {a₀ : Fin 6 → ℝ} (r : Physical d L hi a₀ K) (hL : b.Q ≤ L) (u : ∀ i, 0 ≤ α i) (j : 0 ≤ s) :
    ∀ᵐ z, ∀ᵐ p ∂Species.μ, p.1 = 3 → force r (realTime α s) (z,p) = 0 := by
  let a := Sensors.radial _ b.box F hi
  let U := data (state d (realTime α s))
  have H := sensors d hi u j
  rw [← state_real d u j] at H
  have P : ∀ᵐ z, ∀ᵐ y ∂Species.μ,
      scattering r (state d (realTime α s)) (z,y) = a.law v.a.p b.P (atPoint U z) y :=
    collision_law (r.evolution.run 0).source H 0
  have i := state_input d hL (realTime α s)
  filter_upwards [P,H,RelFiber.curry_ae ENNReal.one_ne_top U,
    Measure.ae_ae_of_ae_prod i.ae,Measure.ae_ae_of_ae_prod
      (pack_ae (input_drive r hL i))] with z k h m l e
  have g : a.w.number 4 (atPoint U z) = 0 := by
    rw [(a.counts h.1 4).2]
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (EventuallyEq.trans m l) 4] with p q
    change atPoint U z (4,p) = state d (realTime α s) (z,4,p) at q
    rw [q,Pi.zero_apply,mul_eq_zero]
    exact Or.inr (absent _ _ _ (by norm_num))
  filter_upwards [k,e] with p y t w
  rcases p with ⟨l,p⟩
  change l = 3 at w
  subst l
  have b : Angular.slot (state d (realTime α s)) 3 = 0 := by
    funext t
    exact absent _ _ (t.1,3,t.2) (by norm_num)
  rw [force,t,drive,Pi.sub_apply,y,Helium.law_ash a _ _ _ g p]
  rw [transport,Angular.advect,Angular.derivative,show (z,(3:Fin 6),p).2.1 = 3 from rfl,b,fderiv_zero]
  exact sub_zero 0

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
