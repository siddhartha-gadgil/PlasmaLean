/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdDipole

/-! # Separating the stress allowance from the current allowance -/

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

open InnerProductSpace Mollifier.Residual

variable {s : Space →ₗ[ℝ] Space} {m : Mixture}

theorem reserve_shape (k : Moments) (v u : Space) (s : Space →ₗ[ℝ] Space)
    (a : 0 ≤ shape (k.count l (P + thirdTrace ((20:ℝ) • s))) 0
      (k.adjust weights l) (axes ((20:ℝ) • s)) u)
    (b : |⟪v,u⟫| ≤ 0.95 * k.count l P) :
    0 ≤ shape (k.count l (P + thirdTrace s)) v (k.adjust weights l) (axes s) u := by
  have i : thirdTrace ((20:ℝ) • s) = 20 * thirdTrace s := by
    rw [thirdTrace,thirdTrace,← mul_div_assoc,Finset.mul_sum]
    simp only [LinearMap.smul_apply,real_inner_smul_left]
  have t : shape (k.count l (P + thirdTrace ((20:ℝ) • s))) 0
      (k.adjust weights l) (axes ((20:ℝ) • s)) u + 19 * k.count l P + 20 * ⟪v,u⟫ =
      20 * shape (k.count l (P + thirdTrace s)) v (k.adjust weights l) (axes s) u := by
    rw [shape,shape,Moments.adjusted,Moments.adjusted,deviator,deviator,i,
      inner_zero_left]
    simp only [LinearMap.smul_apply,real_inner_smul_left,Moments.count]
    ring
  linarith only [a,(abs_le.mp b).1,t]

theorem reserve_packet {H d : ℝ} {f : Matched.Seed} {v : Space}
    (h : m.Solves q l P Rₘ 0 ((20:ℝ) • s))
    (hl : 0 < l) (pd : 0 ≤ d) (b : Envelope Rₘ H f.packet.f)
    (a : ∀ u : Space, f.packet.f u ≠ 0 → |⟪v,u⟫| ≤ 0.95 * (m.moments l).count l P)
    (p : Space) :
    0 ≤ Layer.density f.packet d l (m.number l P s) v
      ((m.moments l).adjust weights l) (axes s) p := by
  let u := l⁻¹ • p
  by_cases z : f.packet.f u = 0
  · simp [Layer.density,show f.packet.f (l⁻¹ • p) = 0 from z]
  have e := mem_closedBall_zero_iff.mp (b.support (subset_tsupport _ z))
  unfold Mixture.Solves at h
  have i := (div_nonneg h.nonnegative zero_le_two).trans (h.range u e).2.2.1
  exact mul_nonneg (mul_nonneg (by positivity) (f.packet.p _))
    (reserve_shape (m.moments l) v u s i (a _ z))

theorem ElectronRadius.nonneg (p : ElectronRadius z R)
    (a : 0 < q) (hl : l ∈ Ioc (0:ℝ) 1) (e : 0 ≤ P)
    (w : 2*R*(l*‖j‖) ≤ q*P)
    (h : (calibrated z).Solves q l P Rₘ 0 ((20:ℝ) • s))
    {H : ℝ} (b : (calibrated z).Envelopes Rₘ H) (y : Species.Momentum) :
    0 ≤ ((calibrated z).profile q l P j s).val y := by
  rcases y with ⟨i,u⟩
  fin_cases i <;> simp only [Mixture.profile,Mixture.modulate,Densities.val]
  · exact reserve_packet h hl.1 (by norm_num) b.D (fun x => (p.dipoles a hl w x).1) u
  · apply reserve_packet h hl.1 (by norm_num) b.T _ u
    intro x _
    rw [inner_zero_left,abs_zero]
    exact mul_nonneg (by norm_num) (Moments.count_nonneg _ e _)
  · exact reserve_packet h hl.1 zero_le_one b.E (fun x => (p.dipoles a hl w x).2) u
  all_goals exact le_rfl

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
