/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumScore

/-! # Both calibrated fuel packets are positive at the chosen momenta -/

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

open Bath (gasMax gasMax_pos)
open Bath.Burn (window window_filter energyAt)
variable {θ m l : ℝ}

theorem gaussian (ht : θ ∈ Icc (15:ℝ) 15.01) (h : energyAt θ p ≤ 199) :
    0 < (Species.Packet.fuel ht).f p := by
  have e : Bath.Burn.window (energyAt θ p) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [h] : 1 ≤ 200-energyAt θ p)
  have g : 0 < (window_filter.cut ht).mass :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.99999) (window_filter.cut ht).mass_bound.1
  change 0 < gasMax 1 p * (Bath.Burn.window (energyAt θ p) * (1/2)) / (window_filter.cut ht).mass
  rw [e]
  exact div_pos (mul_pos (gasMax_pos zero_lt_one _) (by norm_num)) g

theorem ion_positive (ht : θ ∈ Icc (15:ℝ) 15.01)
    (a : 0 < m) (r : 0 < restEnergy m) {u : ℝ → Space → ℝ} (h : ∀ x, u 0 x = 1)
    (k : Local.quadratic (restEnergy m) p ≤ 199) :
    ∀ G : Species.Packet (survivorLaw ht m u 0), 0 < G.f p := by
  have t := (by norm_num : (0:ℝ) < 15).trans_le ht.1
  let b := restEnergy m * ((299792458:ℝ)⁻¹ * (Real.sqrt (m/θ))⁻¹)
  have q : 0 < b := by unfold b; positivity
  have e : fuelMomentum m θ = fun x => b • x := by
    funext x
    simp only [fuelMomentum,scaled,b,smul_smul]
  have b₀ := quadratic_scaled a t (b⁻¹ • p)
  simp only [e,smul_inv_smul₀ q.ne'] at b₀
  rw [survivorLaw,e,show u 0 = fun _ => 1 from funext h]
  intro G
  rw [packet_unique G ((Species.Packet.fuel ht).expand b q)]
  exact div_pos (gaussian ht (b₀.symm.trans_le k)) (pow_pos q _)

theorem packet_pair {a : Preparation} (x : Zone a c 1)
    (m : 0.99 ≤ l) (h : ‖p‖ = 27000) :
    0 < (calibrated x).D.packet.f (l⁻¹ • p) ∧ 0 < (calibrated x).T.packet.f (l⁻¹ • p) := by
  obtain ⟨u,v⟩ := sample_windows l m h
  have i : 0 < (Species.packets x 0).f (l⁻¹ • p) :=
    ion_positive a.ht (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.positive.1 x.d.init₁ u _
  have j : 0 < (Species.packets x 1).f (l⁻¹ • p) :=
    ion_positive a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
      Collision.positive.2.1 x.d.init₂ v _
  exact ⟨mul_pos (by norm_num : (0:ℝ) < 2) i,mul_pos (by norm_num : (0:ℝ) < 2) j⟩

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
