/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesLead

/-! # Exact balance of the principal spherical harmonic -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Rel.Mild.Pulse.Retarded.Tilt
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

theorem aux_balance (d : ℝ) (n : ℕ) (s : ℝ) (z : Species.Phase) :
    eigen n * weight 1 d z * a.aux d n X s z = X s z * (1-a.mode n z.2.1) := by
  by_cases k : z.2.1 ∈ a.lost ∧ n ≠ 0
  · have p := Nat.pos_of_ne_zero k.2
    have u : 0 < eigen n := by unfold eigen; positivity
    have v := Real.sqrt_pos.mpr (square_pos d z.2.2)
    simp only [aux,weight,Pi.one_apply]
    field_simp
  simp [aux,mode,k]

theorem balance (h : Radial X) (d : ℝ) (n : ℕ) (s : ℝ) (z : Species.Phase) :
    deriv (fun t => a.lead d n X t z) s +
    eigen n * weight a.k d z * a.lead d n X s z +
    eigen n * weight 1 d z * a.aux d n X s z = X s z := by
  rw [aux_balance]
  simp only [lead]
  rw [deriv_mul_const_field,solve_deriv _ h]
  ring

theorem generator_packet (κ : Fin 6 → ℝ) (h : Radial X) (b : Space)
    (n : ℕ) (t : ℝ) (z : Species.Phase) :
    generator κ (packet X b n t) z =
      κ z.2.1 / ‖z.2.2‖^3 * (X t z *
        (lower n b z.2.2 * ⟪z.2.2,b⟫^(n-2) - eigen n * ⟪z.2.2,b⟫^n)) := by
  unfold generator
  congr 1
  exact lap_power _ _ _ _ _ (fun p hp => congrArg (· * ⟪p,b⟫^n)
    (h.constant _ _ _ _ _ hp))

def below (d : ℝ) (n : ℕ) (b : Space) (X : ℝ → Species.Phase → ℝ)
    (s : ℝ) (z : Species.Phase) :=
  a.lead d n X s z * (weight a.k d z * lower n b z.2.2) +
  a.aux d n X s z * (weight 1 d z * lower n b z.2.2)

theorem below_radial (h : Radial X) (d : ℝ) (n : ℕ) (b : Space) :
    Radial (a.below d n b X) := by
  have g := times a.k (a.lead_radial h d n) d n b
  have j := times 1 (a.aux_radial h d n) d n b
  refine ⟨g.toProfile.add j.toProfile,?_⟩
  intro t x i p p' e
  exact congrArg₂ (· + ·) (g.constant t x i p p' e) (j.constant t x i p p' e)

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
