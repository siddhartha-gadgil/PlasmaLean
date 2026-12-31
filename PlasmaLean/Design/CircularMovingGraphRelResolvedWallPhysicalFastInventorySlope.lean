/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryBalance

/-! # Derivative of fast-ion energy on any finite region -/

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


namespace Inventory

variable {A : Set Space} {R K t : ℝ}

/-- Compare the derivative of the limiting stored kinetic energy with
the actual birth and conversion powers, on any positive-time interval. -/
theorem Probe.slope (o : Probe A (heat R)) (n : Reaches b.P L R) (m : volume A ≠ ⊤)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (f : L ≤ F) (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ V : ℝ → ℝ, ContinuousOn V (Ioo 0 10) ∧
    (∀ t ∈ Ioo 0 10, HasDerivAt (fun r => o.op (Y r)) (V t) t) ∧
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioo s 10, |power r A t - V t| ≤ η := by
  obtain ⟨V,j,v₀⟩ := h.uncut f y
  refine ⟨fun t => o.op (V t),o.op.continuous.comp_continuousOn j,?_,?_⟩
  · intro t ht
    exact o.op.hasFDerivAt.comp_hasDerivAt t (v₀ t ht).1
  have q : 0 < ‖o.op‖+1 := by positivity
  obtain ⟨H,g,k⟩ := c.reaction h f y p (div_pos e q)
  refine ⟨H,g,?_⟩
  intro α l a K r t ht
  obtain ⟨_,U,_,u,_,N,M,b₀,i⟩ := k α l a r t (Ioo_subset_Icc_self ht)
  obtain ⟨_,X,x₀,_,d₁⟩ := v₀ t ⟨p.1.trans ht.1,ht.2⟩
  have j : X = U := Lp.ext (x₀.trans u.symm)
  subst X
  refine (o.balance n r m b₀ ?_).trans ?_
  · filter_upwards [i,d₁] with z z₁ z₂
    filter_upwards [z₁,z₂.2.2.2] with y w₁ w₂
    rw [Pi.sub_apply,w₁.1,w₁.2,w₂,sub_sub_cancel]
  rw [← mul_div_assoc,div_le_iff₀ q]
  nlinarith [norm_nonneg o.op]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
