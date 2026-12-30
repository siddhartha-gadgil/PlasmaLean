/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesAux

/-! # Polynomial descent for the finite and infinite angular equations -/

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

theorem descend (h : Radial X) {d : ℝ} (p : 0 < d)
    (m : ∀ s z, X s z ≠ 0 → d ≤ ‖z.2.2‖) (n : ℕ) (b : Space) :
    a.rhs (packet (a.lead d n X) b n) (packet (a.aux d n X) b n) +
      packet (a.below d n b X) b (n-2) = packet X b n := by
  funext s z
  rw [Pi.add_apply,Pi.add_apply,rhs,generator_packet _ (a.lead_radial h d n),
    generator_packet _ (a.aux_radial h d n)]
  simp only [packet,below]
  rw [deriv_mul_const_field,← a.balance h d n s z]
  by_cases j : d ≤ ‖z.2.2‖
  · rw [weight_eq _ p _ j,weight_eq _ p _ j]
    ring
  have l : ∀ t, X t z = 0 := fun t => by_contra (fun e => j (m t z e))
  have v : a.lead d n X s z = 0 := by rw [lead,solve_support _ _ _ _ _ l,zero_mul]
  have u : a.aux d n X s z = 0 := by rw [aux,l,zero_mul]
  rw [u,v]
  ring

theorem attainable_packet (h : Radial X) (b : Space) (n : ℕ) :
    a.Attain (packet X b n) := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    obtain ⟨A,_,d,l,m⟩ := h.support
    have j := a.initial_pair h d n b
    have v : a.Attain (packet (a.below d n b X) b (n-2)) := by
      by_cases k : 2 ≤ n
      · exact ih (n-2) (by omega) (a.below_radial h d n b)
      have eq : packet (a.below d n b X) b (n-2) = 0 := by
        funext t z
        have u : n ≤ 1 := by omega
        unfold packet below lower
        interval_cases n <;> simp
      exact eq.symm ▸ a.attain_zero
    obtain ⟨_,U,V,f,e⟩ := v
    refine ⟨h.toProfile.packet b n,_,_,j.add f,?_⟩
    rw [rhs_add j f,e]
    exact a.descend h l (fun t z i => (m t z i).2.1) n b

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
