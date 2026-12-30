/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPacket

/-! # The tritium angular density is positive along the launched current -/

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

variable {a : Preparation} {q l P : ℝ} {σ : Space →ₗ[ℝ] Space} {j : Space}

def strength (x : Zone a c 1) (q l : ℝ) :=
  let k := (calibrated x).moments l
  2*k.AE/(q*l*k.determinant)

theorem strength_pos (x : Zone a c 1) (hq : 0 < q) (hl : 0 < l) :
    0 < strength x q l := by
  let k := (calibrated x).moments l
  exact div_pos (mul_pos (by norm_num) k.ae) (mul_pos (mul_pos hq hl) k.invertible)

def weightD (x : Zone a c 1) (q l : ℝ) (p : Space) :=
  (1/2:ℝ) / l^3 * (calibrated x).D.packet.f (l⁻¹ • p) * (strength x q l * l⁻¹)

theorem coeff_pos (x : Zone a c 1) (hq : 0 < q) (hl : 0.99 ≤ l) (k : ‖p‖ = 27000) :
    0 < weightD x q l p := by
  have m : 0 < l := by linarith only [hl]
  exact mul_pos (mul_pos (by positivity) (packet_pair x hl k).1)
    (mul_pos (strength_pos x hq m) (inv_pos.mpr m))

theorem shape_tensor (N : ℝ) (v : Space) (c : Slots → ℝ) (b : Slots → Space) (u : Space) :
    shape N 0 c b u = shape N v c b (-u) + ⟪v,u⟫ := by
  simp only [shape,Layer.tensor,tracefree,inner_zero_left,inner_neg_right,neg_sq,norm_neg]
  ring

theorem tritium_at_sample (x : Zone a c 1) (hq : 0 < q) (hl : 0.99 ≤ l)
    (k : ‖p‖ = 27000) (m : 0 < ⟪p,j⟫)
    (h : 0 ≤ ((calibrated x).profile q l P j σ).D (-p)) :
    0 < ((calibrated x).profile q l P j σ).T p := by
  have r : 0 < l := by linarith only [hl]
  have b := packet_pair x hl k
  let Y := calibrated x
  let g := Y.moments l
  let N := Y.number l P σ
  let C := g.adjust weights l
  let A := axes σ
  have e : 0 < ⟪g.deuteron q l j,l⁻¹ • p⟫ := by
    change 0 < ⟪strength x q l • j,l⁻¹ • p⟫
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm p j]
    exact mul_pos (strength_pos x hq r) (mul_pos (inv_pos.mpr r) m)
  change 0 ≤ (1/2:ℝ)/l^3 * Y.D.packet.f (l⁻¹ • (-p)) *
    shape N (g.deuteron q l j) C A (l⁻¹ • (-p)) at h
  rw [smul_neg,deuterium x _ _ (norm_neg _)] at h
  have n := nonneg_of_mul_nonneg_right h
    (mul_pos (by positivity : 0 < (1/2:ℝ)/l^3) b.1)
  change 0 < (1/2:ℝ)/l^3 * Y.T.packet.f (l⁻¹ • p) *
      shape N 0 C A (l⁻¹ • p)
  rw [shape_tensor N (g.deuteron q l j)]
  exact mul_pos (mul_pos (by positivity) b.2) (add_pos_of_nonneg_of_pos n e)

theorem aimed (h : j ≠ 0) : ∃ p : Space, ‖p‖ = 27000 ∧ 0 < ⟪p,j⟫ := by
  have p := norm_pos_iff.mpr h
  refine ⟨(27000/‖j‖) • j,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 27000/‖j‖),div_mul_cancel₀ _ p.ne']
  rw [real_inner_smul_left]
  exact mul_pos (by positivity) (real_inner_self_pos.mpr h)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
