/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSolve

/-! # Exact range for every angular polynomial packet -/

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


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

theorem Radial.lap_packet (h : Radial X) (b : Space) (n : ℕ) (t : ℝ) (z : Species.Phase) :
    Exposure.lap (packet X b n t) z =
      primary 1 z.2.1 / ‖z.2.2‖^3 * (X t z *
        (lower n b z.2.2 * ⟪z.2.2,b⟫^(n-2) - eigen n * ⟪z.2.2,b⟫^n)) := by
  unfold Exposure.lap
  congr 1
  exact lap_power _ _ _ _ _ (fun p hp => congrArg (· * ⟪p,b⟫^n)
    (h.constant _ _ _ _ _ hp))

theorem Radial.packet_reachable (h : Radial X) (b : Space) (n : ℕ) :
    Reachable (packet X b n) := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    obtain ⟨A,_,d,l,m⟩ := h.support
    let G := Exposure.solve d (eigen n) X
    let H (t : ℝ) (z : Species.Phase) := G t z * (weight d z * lower n b z.2.2)
    have g : Radial G := h.solve d (eigen n)
    have u : Trial G := ⟨g.toProfile,fun z => solve_start _ _ _ z⟩
    have v : Reachable (packet H b (n-2)) := by
      by_cases k : 2 ≤ n
      · exact ih (n-2) (by omega) (g.times d n b)
      have eq : packet H b (n-2) = 0 := by
        funext t z
        have a : n ≤ 1 := by omega
        unfold packet H lower
        interval_cases n <;> simp
      exact eq.symm ▸ reachable_zero
    obtain ⟨_,W,f,e⟩ := v
    refine ⟨h.toProfile.packet b n,packet G b n + W,(u.packet b n).add f,?_⟩
    rw [forced_add (g.toProfile.packet ..) f.toProfile,e]
    funext t z
    rw [Pi.add_apply,Pi.add_apply,forced,g.lap_packet]
    simp only [packet,H,G]
    rw [deriv_mul_const_field,solve_deriv h]
    by_cases k : d ≤ ‖z.2.2‖
    · rw [weight_eq l z k]
      ring
    have a : ∀ t, X t z = 0 := fun s => by_contra (fun e => k (m s z e).2.1)
    rw [solve_support _ _ _ z a,a t]
    ring


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
