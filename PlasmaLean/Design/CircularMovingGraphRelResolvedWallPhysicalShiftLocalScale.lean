/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSurfaces

/-! # Scaling a regular zero and its local strip bound to SI -/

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

variable {ℓ : ℝ} {B : Space → Space} {k : Collar B}

theorem scale_regular {f : Space → ℝ} {z : Space} (h : ContDiff ℝ ∞ f)
    (p : 0 < ℓ) (n : gradient f z ≠ 0) :
    gradient (fun x : Space => f (ℓ⁻¹ • x)) (ℓ • z) ≠ 0 := by
  let g := fun x : Space => f (ℓ⁻¹ • x)
  have a : ContDiff ℝ ∞ g := h.comp (show ContDiff ℝ ∞ (fun x : Space => ℓ⁻¹ • x) by fun_prop)
  have c : g ∘ (fun x : Space => ℓ • x) = f := by
    ext
    simp [g,inv_smul_smul₀ p.ne']
  have e := (a.differentiable (by simp) (ℓ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul ℓ)
  change HasFDerivAt (g ∘ (fun x : Space => ℓ • x)) _ z at e
  rw [c] at e
  intro bad
  change gradient g (ℓ • z) = 0 at bad
  have u : ∀ v : Space, ⟪gradient f z, v⟫ = 0 := by
    intro v
    rw [inner_gradient_left,e.fderiv,ContinuousLinearMap.comp_apply,
      ←inner_gradient_left,bad,inner_zero_left]
  exact n (inner_self_eq_zero.mp (u _))

theorem local_height_compact (m : Mask k) (c : IsCompact (closure k.Ω)) :
    HasCompactSupport (m.localize k.h) := by
  apply c.of_isClosed_subset (isClosed_tsupport _)
  intro z a
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr (show m.localize k.h =ᶠ[𝓝 z] fun _ => 0 by
    filter_upwards [m.off z (fun i => h (subset_closure i))] with x hx
    rw [Mask.localize,hx,zero_smul])) a

/-- The mask equals one on the observation patch. Its local zero strip
thus costs at most the scaled reference strip, with cubic volume factor. -/
theorem scale_strip (g : Orbit.Geometry k v ε U) (r : Passage.Patch k U)
    (p : 0 < ℓ) :
    ∃ C > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      volume.real (tsupport (fun z : Space => r.η (ℓ⁻¹ • z)) ∩
        {z | |r.m.localize k.h (ℓ⁻¹ • z)| ≤ δ}) ≤ C * δ := by
  obtain ⟨c,q,t⟩ := g.thin
  refine ⟨ℓ^3 * c,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with δ a b
  have j : IsCompact (k.strip δ) :=
    g.compact.of_isClosed_subset (strip_closed k δ) (fun _ hz => hz.1)
  have l : IsCompact (Dilation.back ℓ ⁻¹' k.strip δ) := by
    rw [← Dilation.scaled_region p]
    exact j.image (by fun_prop)
  refine (measureReal_mono ?_ l.measure_lt_top.ne).trans ?_
  · rintro z ⟨h,w⟩
    have f : ℓ⁻¹ • z ∈ tsupport r.η :=
      tsupport_comp_subset_preimage r.η
        (show Continuous (fun z : Space => ℓ⁻¹ • z) by fun_prop) h
    have e := r.support f
    exact ⟨e.1,by
      change |k.h (ℓ⁻¹ • z)| ≤ δ
      rw [← (r.m.inside k.h e).eq_of_nhds]
      exact w⟩
  rw [Dilation.volume_scale p (k.strip_measurable δ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (t δ ⟨a,le_of_lt b⟩) (pow_nonneg p.le _)

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
