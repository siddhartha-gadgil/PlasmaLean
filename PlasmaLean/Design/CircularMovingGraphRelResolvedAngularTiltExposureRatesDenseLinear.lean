/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRates
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseTotal

/-! # Finite packet sums are a linear class with annular momentum support -/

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

namespace PolynomialPackets

variable {G : Species.Phase → ℝ}

theorem radial_scale (h : Radial (fun _ => G)) (r : ℝ) :
    Radial (fun _ z => G z * r) := by
  refine ⟨h.toProfile.mul (Y:=fun _ _ => r) (fun _ => contDiff_const),?_⟩
  exact fun t x i p q j => congrArg (· * r) (h.constant t x i p q j)

theorem packet_scale (h : Packets G) (r : ℝ) : Packets (r • G) := by
  intro P z a f
  refine h (fun X => P (r • X)) (by rwa [smul_zero]) ?_ ?_
  · intro X Y m n
    rw [smul_add]
    exact a _ _ m n
  intro X u v n
  convert f _ (radial_scale u r) v n using 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,packet]
  ring

theorem packet_power (h : Radial (fun _ => G)) (a : Coeff) (b : Space) (n : ℕ) :
    Packets (fun z => G z * (a.val z.2.1 z.1 * ⟪z.2.2,b⟫^n)) := by
  intro P _ _ f
  have k : Radial (fun _ z => G z * (1 * a.val z.2.1 z.1)) :=
    scaled h a (g:=fun _ => 1) contDiff_const
  convert f _ k b n using 1
  funext x
  simp only [packet,one_mul,mul_assoc]

theorem packet_sum {Y : Species.Phase → ℝ} (h : Packets G) (k : Packets Y) :
    Packets (G+Y) := fun P z a f => a _ _ (h P z a f) (k P z a f)

theorem packet_mem (h : Packets G) : MemLp G 2 Species.ν := by
  refine h (fun X => MemLp X 2 Species.ν) (MemLp.zero) (fun _ _ a b => a.add b) ?_
  intro A k b n
  exact (test (k.packet_reachable b n).1).mem

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
