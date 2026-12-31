/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdStress
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdIons

/-! # Explicit allowable relative stress for the actual three initial populations -/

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

variable {s : Space →ₗ[ℝ] Space}

/-- The common tolerance for the stress is independent of the momentum
radius used in the dipole. No inverse square of a common cut-off is used
in the current condition. -/
theorem ElectronRadius.stress_reserve (d : ElectronRadius z R) (a : 0 < q)
    (p : l ∈ Ioc (0:ℝ) 1) (e : 0 ≤ P)
    (h : 2*R*(l*‖j‖) ≤ q*P)
    (b : ∀ y : Space, |⟪s y,y⟫| ≤ 1/128 * P * ‖y‖^2)
    (u : Species.Momentum) :
    0 ≤ ((calibrated z).profile q l P j s).val u := by
  let k := (calibrated z).moments l
  have i : k.total ≤ 35 := (current_moments z (Ioc_subset_Icc_self p)).1
  have v : 630000000 ≤ k.Q := fourth_floor z (Ioc_subset_Icc_self p)
  rcases u with ⟨i₀,w⟩
  fin_cases i₀ <;> simp only [Mixture.profile,Mixture.modulate,Mixture.number,Densities.val]
  · refine packet_density (Z:=0.25) k p.1 e (by norm_num) b ?_
      (deuterium_radius z) (d.fuel_term a p e h) w
    linarith only [v,i]
  · refine packet_density (Z:=0) k p.1 e (by norm_num) b ?_
      (tritium_radius z) (fun x _ => by simp) w
    linarith only [v,i]
  · refine packet_density (Z:=0.95) k p.1 e zero_le_one b ?_
      (radius_electron z).2 (fun x => (d.dipoles a p h x).2) w
    linarith only [v,i]
  all_goals exact le_rfl

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
