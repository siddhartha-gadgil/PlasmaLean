/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelMatch

/-! # Vanishing thermal-helium source all along the tritium orbit -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

theorem orbit_fixed (d : Loaded b W S w Λ) (s : ℝ) (z : Species.Phase) (j : z.2.1 ≠ 1) :
    orbit d s z = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z := by
  rw [orbit_eq,orbit_zero,resting,ite_eq_right j,sub_self,mul_zero,add_zero]

theorem orbit_ash (r : Physical d L hi α K) (hL : b.Q ≤ L) (hs : 0 ≤ s) :
    ∀ᵐ z, ∀ᵐ p ∂Species.μ, p.1 = 3 → source r s (z,p) = 0 := by
  let a := Sensors.radial _ b.box F hi
  let U := data (orbit d s)
  have H := orbit_sensors d hi hs
  have P : ∀ᵐ z, ∀ᵐ y ∂Species.μ,
      scattering r (orbit d s) (z,y) = a.law v.a.p b.P (atPoint U z) y :=
    collision_law (r.evolution.run 0).source H 0
  filter_upwards [P,H,RelFiber.curry_ae ENNReal.one_ne_top U,
    Measure.ae_ae_of_ae_prod (orbit_input d hL hs).ae,Measure.ae_ae_of_ae_prod
      (pack_ae (drive_mem r hL hs))] with z k h m l e
  have g : a.w.number 4 (atPoint U z) = 0 := by
    rw [(a.counts h.1 4).2]
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (EventuallyEq.trans m l) 4] with p q
    change atPoint U z (4,p) = orbit d s (z,4,p) at q
    rw [q,orbit_fixed d s (z,4,p) (by norm_num),Pi.zero_apply,mul_eq_zero]
    exact Or.inr rfl
  filter_upwards [k,e] with p y t u
  rcases p with ⟨j,p⟩
  change j = 3 at u
  subst j
  have w : Angular.slot (orbit d s) 3 = 0 := by
    funext t
    exact orbit_fixed d s (t.1,3,t.2) (by norm_num)
  rw [source,t,drive,Pi.sub_apply,y,Helium.law_ash a _ _ _ g p]
  rw [transport,Angular.advect,Angular.derivative,show (z,(3:Fin 6),p).2.1 = 3 from rfl,w,fderiv_zero]
  exact sub_zero 0

variable {f g : Species.Momentum → ℝ} {R' : ℝ}

theorem read_none {U : PhaseHilbert} (a : ∀ᵐ z, ∀ᵐ p ∂Species.μ, p.1 = 3 → U (z,p) = 0) (m : Mask f R) (n : Mask g R')
    (k : ∀ y : Species.Momentum, y.1 ≠ 3 → y.1 ≠ 5 → ‖y.2‖ ≠ 0 → f y = g y) :
    read (chargeUnit ε) L f U = read (chargeUnit ε) L g U := by
  refine Lp.ext ((toCurrent_eq _ _ (m.mem _)).trans (EventuallyEq.trans ?_
    (toCurrent_eq _ _ (n.mem _)).symm))
  filter_upwards [a] with z a
  unfold currentPart
  apply integral_congr_ae
  filter_upwards [a] with y u
  by_cases i : y.1 = 3
  · rw [u i,mul_zero,mul_zero]
  by_cases j : y.1 = 5
  · have w : cutoffWeight (chargeUnit ε) L y = 0 := by
      rcases y with ⟨l,p⟩
      change l = 5 at j
      subst l
      exact Helium.neutron _ _ _
    rw [w,smul_zero,smul_zero]
  by_cases z : ‖y.2‖ = 0
  · have w : cutoffWeight (chargeUnit ε) L y = 0 := by
      unfold cutoffWeight
      by_cases t : y ∈ CapLocal.slab L
      · rw [indicator_of_mem t,Species.weight,Average.V,norm_eq_zero.mp z,smul_zero]
        simp [Species.electric]
      rw [indicator_of_notMem t]
    rw [w,smul_zero,smul_zero]
  rw [k y i j z]
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
