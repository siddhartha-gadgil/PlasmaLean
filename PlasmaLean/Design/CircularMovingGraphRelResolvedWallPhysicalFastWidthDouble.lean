/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthSpatial

/-! # Factor two improvement over the sufficient current test -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

theorem twice_shape {d H : ℝ} {m : Matched.Seed} {v : Space}
    {c : Slots → ℝ} {b : Slots → Space}
    (hl : 0 < l) (pd : 0 ≤ d) (s : Envelope Rₘ H m.packet.f)
    (a : ∀ u : Space, ‖u‖ ≤ Rₘ → shape N v c b u ∈ Icc (N/2) (3*N/2))
    (p : Space) :
    0 ≤ Layer.density m.packet d l N ((2:ℝ) • v) c b p := by
  let u := l⁻¹ • p
  by_cases z : m.packet.f u = 0
  · simp [Layer.density,show m.packet.f (l⁻¹ • p) = 0 from z]
  have e := mem_closedBall_zero_iff.mp (s.support (subset_tsupport _ z))
  have k : shape N ((2:ℝ) • v) c b u =
      (3*shape N v c b u - shape N v c b (-u))/2 := by
    simp only [shape,real_inner_smul_left,Layer.tensor,tracefree,inner_neg_right,norm_neg,neg_sq]
    ring
  have t : 0 ≤ shape N ((2:ℝ) • v) c b u := by
    linarith only [k,(a u e).1,(a (-u) (by rwa [norm_neg])).2]
  exact mul_nonneg (mul_nonneg (by positivity) (m.packet.p _)) t

theorem twice {m : Mixture} {s : Space →ₗ[ℝ] Space} {H : ℝ}
    (h : m.Solves q l P Rₘ j s) (hl : 0 < l) (e : m.Envelopes Rₘ H)
    (y : Species.Momentum) :
    0 ≤ (m.profile q l P ((2:ℝ) • j) s).val y := by
  unfold Mixture.Solves at h
  rcases y with ⟨i,p⟩
  fin_cases i <;> simp only [Mixture.profile,Mixture.modulate,Densities.val,
    Moments.deuteron,Moments.electron]
  · rw [smul_comm]
    exact twice_shape hl (by norm_num) e.D (fun u z => (h.range u z).1) p
  · have a := twice_shape (v:=0) hl
      (by norm_num : (0:ℝ) ≤ 1/2) e.T (fun u z => (h.range u z).2.2) p
    rw [smul_zero] at a
    exact a
  · rw [smul_comm (-(m.moments l).AD / (q*l*(m.moments l).determinant))]
    exact twice_shape hl zero_le_one e.E (fun u z => (h.range u z).2.1) p
  all_goals exact le_rfl

/-- The uniform proof reserved the interval [N/2,3N/2] on the whole support.
Reversal of momentum recovers the unused factor two without changing the
local stress estimate. -/
theorem Calibration.double {m : Mixture} (h : Calibration m q η Rₘ C)
    (hl : l ∈ Ioc (0:ℝ) 1) (hp : 0 ≤ P) (s : Space →ₗ[ℝ] Space)
    (b : ∀ u, |⟪s u,u⟫| ≤ η * P * ‖u‖^2) (d : l * ‖j‖ ≤ (2 * η) * P)
    (y : Species.Momentum) :
    0 ≤ (m.profile q l P j s).val y := by
  obtain ⟨_,e⟩ := h.packets
  have a : l * ‖(2:ℝ)⁻¹ • j‖ ≤ η * P := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith only [d]
  have v := twice (h.uniform l hl _ hp _ s b a).2 hl.1 e y
  rwa [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at v

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
