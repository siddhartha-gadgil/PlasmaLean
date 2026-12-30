/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialFamily

/-! # Uniform cell bounds and electron counts for the relaxed profiles -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

theorem UniformSeed.law (a : UniformSeed d H) : (data H : Species.Phase → ℝ) =ᵐ[Species.ν] H := by
  rw [data,dite_eq_left a.finite]
  exact a.finite.coeFn_toLp

theorem UniformSeed.locals (a : UniformSeed d H) :
    ∀ᵐ z, ∀ᵐ u ∂Species.μ, atPoint (data H) z u = H (z,u) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (data H),
    Measure.ae_ae_of_ae_prod a.law] with z f g
  exact EventuallyEq.trans f g

theorem UniformSeed.sensors (a : UniformSeed d H) :
    let y := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box y.v.M (atPoint (data H) z) ∧ Ceiling Mild.fuels b.P.A (atPoint (data H) z) := by
  intro y
  have j : b.C*b.K ≤ b.P.A + 10*b.N :=
    b.compatible.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) b.compatible.2.2.2.2.2.2.1))
  filter_upwards [a.locals] with z e
  constructor
  · filter_upwards [e] with p q
    rw [q]
    exact ⟨(a.cap _).1,(a.cap _).2.trans j⟩
  filter_upwards [e] with p q _
  rw [q]
  exact ⟨(a.cap _).1,(a.cap _).2.trans b.compatible.1⟩

theorem UniformSeed.electrons (a : UniformSeed d H) :
    let y := Sensors.radial _ b.box F hi
    ∀ᵐ z, y.v.electrons (atPoint (data H) z) =
      y.v.electrons (atPoint d.profile.data.total z) := by
  intro y
  filter_upwards [a.sensors,sensor_box d,a.locals,RelFiber.curry_ae ENNReal.one_ne_top
    d.profile.data.total,Measure.ae_ae_of_ae_prod d.profile.data.law] with z h l w g e
  rw [← y.v.electrons_eq h.1,← y.v.electrons_eq l.1,(y.counts h.1 2).1,(y.counts l.1 2).1]
  apply integral_congr_ae
  filter_upwards [species_ae w 2,species_ae (EventuallyEq.trans g e) 2] with p t q
  change atPoint d.profile.data.total z (2,p) = _ at q
  rw [t,q,a.fixed _ (show (2:Fin 6) ≠ 1 by decide)]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
