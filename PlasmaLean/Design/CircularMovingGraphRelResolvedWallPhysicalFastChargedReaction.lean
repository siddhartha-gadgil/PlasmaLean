/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedRaw

/-! # Uniform strong convergence of all reaction sources, including neutron births -/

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

/-- The phase norm on the right is for **all six** reaction components.
In particular it controls the differential neutron source even for zero
neutron scattering. The density estimate covers the five charged species. -/
theorem Controlled.reaction (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ), ∃ X U : Total,
      (∀ᵐ z, atPoint X z = r.cells t z) ∧ ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
      Bound (⇑(erase X) - ⇑(erase U)) η ∧
      ∃ A B : Species.Phase → ℝ, Bound (A - B) η ∧
        ∀ᵐ z, ∀ᵐ w ∂Species.μ,
          A (z,w) = rawLaw v.a.p b.P (r.cells t z) w ∧
          B (z,w) = rawLaw v.a.p b.P (atPoint U z) w := by
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨C,j,k⟩ := costAt b L hi
  let δ := η / (C+1)
  have l : 0 < δ := by unfold δ; positivity
  have o : C*δ+δ = η := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ η (by positivity)

  obtain ⟨H,q,o₀⟩ := c.slices h y p l
  refine ⟨H,q,?_⟩
  intro α n m K r t b₀
  have tp : t ∈ Icc (0:ℝ) 10 := ⟨p.1.le.trans b₀.1,b₀.2⟩
  obtain ⟨X,U,_,i,j₀,c₀,g,u,v₀⟩ := o₀ α n m r t b₀
  have d := collision_bound a k j i ((Lp.memLp _).ae_eq g.symm) j₀ u v₀ t
  refine ⟨X,U,c₀,g,v₀.mono (by linarith [mul_nonneg j l.le]),_,_,d.mono (by linarith),?_⟩
  filter_upwards [collision_actual a f r c₀,h.reaction f y tp g u a] with z i w
  exact i.and w

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
