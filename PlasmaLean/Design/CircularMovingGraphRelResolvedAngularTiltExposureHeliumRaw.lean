/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumDrive

/-! # Identification of the fast birth slot of the phase source -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem raw_cells (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z : Space, Fuels b.P (atPoint d.profile.data.total z) ∧
      ∀ᵐ y ∂Species.μ, reaction₀ d (z,y) =
        rawLaw v.a.p b.P (atPoint d.profile.data.total z) y := by
  let m := Sensors.radial _ b.box F hi
  filter_upwards [sensor_box d,reaction₀_law d,
    Measure.ae_ae_of_ae_prod (initial_mem d).2,
    RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total] with z h u k w
  have q : ∀ᵐ y ∂Species.μ, m.v.χ y.2 * atPoint d.profile.data.total z y =
      atPoint d.profile.data.total z y := by
    filter_upwards [k,w] with y j a
    change atPoint d.profile.data.total z y = d.profile.data.total (z,y) at a
    rw [a]
    by_cases l : y.2 ∈ closedBall (0:Space) L
    · have g : m.v.χ y.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F y.2 ((mem_closedBall_zero_iff.mp l).trans d.gate)
      rw [g,one_mul]
    rw [j l,mul_zero]
  exact ⟨physical_fuels b.P h.2 le_rfl,
    EventuallyEq.trans u (m.raw_eq v.a.p b.P h.1 h.2 rfl q)⟩

theorem law (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z : Space, (∀ i : Fin 6, i = 0 ∨ i = 1 →
      feed b.P (atPoint d.profile.data.total z) i =ᵐ[Reaction.cap]
        fun p => launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,i,p)) ∧
      ∀ᵐ p, source d 0 (z,4,p) = rawGate v.a.p (atPoint d.profile.data.total z) *
        Reaction.density b.P Local.alpha (atPoint d.profile.data.total z) p := by
  filter_upwards [raw_cells d,source_zero d,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z h b a w₀
  have g : ∀ᵐ y ∂Species.μ, atPoint d.profile.data.total z y =
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,y) := EventuallyEq.trans a w₀
  constructor
  · intro i v
    exact (h.1.fixed i v).trans (ae_restrict_of_ae (species_ae g i))
  have k : ∀ᵐ p : Space, atPoint d.profile.data.total z (4,p) = 0 := by
    filter_upwards [species_ae g 4] with p hp
    rw [hp]
    rfl
  exact EventuallyEq.trans b (EventuallyEq.trans (species_ae h.2 4) (raw_zero h.1 k))

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
