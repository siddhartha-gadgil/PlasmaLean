/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumRaw

/-! # Nonzero fast-helium birth dipole and its laboratory momentum and energy shells -/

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

/-- Both sides of the compact shell are independent of the angular rates. -/
theorem birth_band (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z, ∀ᵐ p : Space, source d 0 (z,4,p) ≠ 0 →
      kinetic p ∈ Ioo (1700:ℝ) 6100 ∧ ‖p‖ ∈ Ioo (110000:ℝ) 215000 ∧ ‖p‖ ≤ L := by
  filter_upwards [law d] with z k
  let U := atPoint d.profile.data.total z
  filter_upwards [k.2,(Reaction.birth_shells b.P U).1,
    Column.Change.Gain.alpha_annular b.P U] with p h g o n
  have f : Reaction.density b.P Local.alpha U p ≠ 0 := by
    intro v
    apply n
    exact h.trans (mul_eq_zero_of_right _ v)
  have m : ‖p‖ ∈ Ioo (110000:ℝ) 215000 := Classical.byContradiction (fun j => f (o j))
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := b.compatible
  exact ⟨Classical.byContradiction (fun j => f (g j)),m,
    m.2.le.trans (((le_max_left _ _).trans s).trans d.room.le)⟩

theorem shell (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z, ∀ᵐ p : Space, source d 0 (z,4,p) ≠ 0 →
      kinetic p ∈ Icc (1:ℝ) 7000 ∧ ‖p‖ ≤ L := by
  filter_upwards [birth_band d] with z h
  filter_upwards [h] with p e g
  obtain ⟨k,_,m⟩ := e g
  exact ⟨⟨by linarith only [k.1],by linarith only [k.2]⟩,m⟩

/-- Every live spatial cell up to null sets gives a strictly negative
projection in the low-energy helium band, for the actual collision and
transport source at zero exposure. -/
theorem signal (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d) (p : 0 < ε) :
    ∀ᵐ z : Space, Live d r z →
      Sign (fun q => source d 0 (z,4,q)) ((J.state w Λ (S (w/Λ))).current z) := by
  filter_upwards [Every.launch_eq r.traces,law d] with z k h a
  have t : 0 < b.P.q := by rw [b.compatible.2.2.2.1]; norm_num
  have f := launch_fuel d.profile.data (charge_pos p) a.scale.1.le a.current
  have g := f.sign t (h.1 0 (Or.inl rfl)) (h.1 1 (Or.inr rfl))
  have u := a.gate
  rw [k] at u
  exact g.shift u h.2

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
