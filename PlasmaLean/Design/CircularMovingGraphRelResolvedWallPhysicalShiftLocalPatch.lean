/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalScale

/-! # A physical patch with a positive zero-level buffer -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

open Orbit.Magnetic

variable {ℓ : ℝ} {B : Space → Space} {k : Collar B} {G : Set Space}

/-- Every scaled patch is regular without a lower bound on the scale. -/
theorem local_scaled (g : Orbit.Geometry k v ε U) (s : Magnetic.Smooth k)
    (r : Passage.Patch k U) (p : 0 < ℓ) (h : ℓ • r.origin ∈ interior G) :
    Nonempty (Local (expand ℓ U) G) := by
  obtain ⟨a,q,e⟩ := r.near
  have f := r.m.regular s.level
  have m : ContDiff ℝ ∞ (fun z : Space => ℓ⁻¹ • z) := by fun_prop
  refine ⟨⟨fun z => r.m.localize k.h (ℓ⁻¹ • z), fun z => r.η (ℓ⁻¹ • z),
    f.comp m,r.smooth.comp m,
    (local_height_compact r.m g.compact).comp_smul (inv_ne_zero p.ne'),
    r.compact.comp_smul (inv_ne_zero p.ne'),fun z => r.range _, ℓ • r.origin,?_,?_,
    scale_regular f p r.regular,h,a*ℓ/2,half_pos (mul_pos q p),?_,scale_strip g r p⟩⟩
  · have l : Tendsto (fun z : Space => ℓ⁻¹ • z) (𝓝 (ℓ • r.origin)) (𝓝 r.origin) := by
      simpa only [inv_smul_smul₀ p.ne'] using m.continuous.tendsto (ℓ • r.origin)
    exact l.eventually r.one
  · rw [inv_smul_smul₀ p.ne']; exact r.zero
  intro z hz y hy hy₀
  have t : ℓ⁻¹ • z ∈ tsupport r.η := tsupport_comp_subset_preimage r.η m.continuous hz
  apply e (ℓ⁻¹ • y) _ hy₀
  apply mem_cthickening_of_dist_le _ _ _ _ t
  rw [dist_shrink p,div_le_iff₀ p]
  exact hy.trans_eq (by ring)

/-- The prepared observation radius contains the whole scaled outer cell.
No restriction on the time for a particle to cross this cell is needed. -/
theorem domain_outer (b : Family J x (Spatial.chargeUnit ε) M 10) (p : 0 < Λ) :
    expand (SI.light * Λ) (outsideRegion v) ⊆ domain b.R Λ := by
  intro z hz
  have e : SI.light⁻¹ • z ∈ expand Λ (outsideRegion v) := by
    change Λ⁻¹ • SI.light⁻¹ • z ∈ outsideRegion v
    rwa [smul_smul,← mul_inv_rev]
  have t := b.volume p (le_refl Λ) (self_subset_thickening p _ e)
  have l := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp t) light_pos.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr light_pos),
    ← mul_assoc,mul_inv_cancel₀ light_pos.ne',one_mul] at l
  rw [domain,mem_ball_zero_iff]
  refine l.trans_lt ((mul_le_mul_of_nonneg_left ?_ light_pos.le).trans_lt
    (lt_add_one (radius b.R Λ)))
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 10)).trans (le_abs_self _)

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
