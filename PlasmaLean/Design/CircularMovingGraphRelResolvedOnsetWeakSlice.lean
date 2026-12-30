/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPhaseTest

/-! # The weak limit on a common time slice -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}
open Pulse.Discrepancy.Rays
open Rel.Kernel.Local
variable {g₀ : SpaceSlots} {v₀ : Species.Momentum → ℝ} {u₀ : Spacetime}
  {φ₀ : Species.Momentum → ℝ}

def reads (t L : ℝ) (g : SpaceSlots) (f : Species.Phase → ℝ) :=
  ∀ᵐ z, ∀ j, ∀ᵐ p, f (z,j,p) = cropped L g j (WithLp.toLp 2 (t,z)) p

theorem swap {P : ℕ → Space → Prop} (h : ∀ᶠ n in atTop, ∀ᵐ z, P n z) :
    ∀ᵐ z, ∀ᶠ n in atTop, P n z := by
  obtain ⟨N,b⟩ := eventually_atTop.1 h
  have k (n : ℕ) : ∀ᵐ z, N ≤ n → P n z := by
    by_cases p : N ≤ n
    · exact (b n p).mono fun _ g _ => g
    exact ae_of_all _ fun _ j => (p j).elim
  filter_upwards [ae_all_iff.mpr k] with z q
  exact eventually_atTop.2 ⟨N,q⟩

theorem weak_slice {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (m : MemLp u₁ 2 Species.ν) (e : reads t L g₀ u₁)
    (k : ∀ᶠ n in atTop, reads t L (fun i => G i n) (u₄ n))
    (l : ∀ᶠ n in atTop, MemLp (u₄ n) 2 Species.ν ∧ ∀ᵐ y ∂Species.ν, ‖u₄ n y‖ ≤ A₁)
    (s : ∀ᵐ z : Space, TestsAt L G g₀ (WithLp.toLp 2 (t,z))) :
    tested u₄ u₁ := by
  apply phase_test m l
  intro φ c h
  have a : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport h
  have i : Integrable (fun y => u₁ y * φ y) Species.ν := m.integrable_mul a
  have j : ∀ᶠ n in atTop, ∀ᵐ z, Integrable
      (fun p => u₄ n (z,p) * φ (z,p)) Species.μ :=
    l.mono fun _ u => (u.1.integrable_mul a).prod_right_ae
  unfold reads at k e
  filter_upwards [i.prod_right_ae,e,swap k,swap j,s] with z b1 b2 b3 b4 b5
  exact slot_limit (φ₀:=fun p => φ (z,p)) (v₀:=fun p => u₁ (z,p))
    (vₙ:=fun n p => u₄ n (z,p))
    (c.comp (continuous_const.prodMk continuous_id)) b1 b2 (b4.and b3) b5

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
