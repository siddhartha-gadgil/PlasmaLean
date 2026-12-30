/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLocate

/-! # True shell-side SI reference for the unprotected inner pressure interface -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

variable {τ β ε : ℝ} {v : Device τ β} {u : Traces v}

theorem tangent (g : Level b d) (a : ContDiff ℝ 9 b.F)
    {B : Space → Space} (c : ∀ q, ∃ z, fderiv ℝ b.F q z = B (b.F q)) :
    ∀ x ∈ frontier O, ⟪(magneticUnit ε • B) x,gradient (scaledLevel d) x⟫ = 0 := by
  rw [g.front]
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,e⟩ := c q
  have l := fderiv_comp q ((scaled_regular g).differentiable (by norm_num) (b.F q))
    (a.differentiable (by norm_num) q)
  rw [show scaledLevel d ∘ b.F = fun _ => 0 from funext (scaled_front g),fderiv_const_apply] at l
  rw [Pi.smul_apply,real_inner_smul_left,real_inner_comm,inner_gradient_left,← e,
    ← ContinuousLinearMap.comp_apply,← l]
  exact mul_zero _

theorem jump {X Y : Space} {a : ℝ} (p : 0 < a) (h : ‖X‖^2 - ‖Y‖^2 = a) :
    X ≠ 0 := by
  intro z
  rw [z,norm_zero] at h
  linarith only [sq_nonneg ‖Y‖,p,h]

def innerReference (v : Device τ β) (ε : ℝ) := magneticUnit ε • v.v.G

/-- The lower-pressure side is nonzero by the pressure jump. Its
extension is the actual shell vacuum field, in SI units. -/
theorem inner (u : Traces v) (p : 0 < ε) :
    ∃ k : Collar (innerReference v ε), ∃ H,
      Located k v.v.V (frontier (inside v)) H ∧ k.h = scaledLevel u.f := by
  have j : frontier (inside v) ⊆ v.v.V := by
    intro x h
    exact v.v.dom.middle ⟨subset_closure (v.v.nested (frontier_subset_closure h)),
      fun t => h.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oi.mem_nhds t))⟩
  have e : (innerFace v).F = Forms.torusMap v.v.R v.v.z := v.wall.first
  have c : ContDiff ℝ 9 (innerFace v).F := v.wall.reg.point_smooth v.i
  refine locate u.first v.v.shellVac.isOpen j
    (contDiffOn_const.smul v.v.shellVac.contDiffOn) ?_ (tangent u.first c ?_)
  · rw [u.first.front,e]
    rintro _ ⟨q,rfl⟩
    rw [innerReference,Pi.smul_apply,v.v.trace₂]
    have h := v.wall.pressure.1
    have a := pulsePermeability_pos
    have b : 0 < 512696.52288 - (461426.870592:ℝ) := by norm_num
    exact smul_ne_zero (magnetic_positive p).ne' (smul_ne_zero h.ne'
      (jump (by positivity) (v.wall.pressure.2.2.2.1 q)))
  intro q
  rw [e,v.v.trace₂]
  exact v.v.tangent₂ q

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
