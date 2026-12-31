/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryIntegrate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryEarly

/-! # Deposit bounded by physical birth energy on every prefix -/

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

variable {A : Set Space}

/-- In a fixed finite observation region, the full ten-second evolution
releases at most the kinetic energy of the fast ions born there, up to any
prescribed uniform rate tolerance. This includes the preparation collar. -/
theorem birth_budget (m : MeasurableSet A) (a : volume A ≠ ⊤)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        alphaEnergy v.a.p r.cells A t ≤ (∫ u in (0:ℝ)..t, birth r A u) + η*t := by
  obtain ⟨Y,y⟩ := h.limit
  obtain ⟨R,n⟩ := reaches b.P L
  obtain ⟨o⟩ := probe m a (heat_mem R)
  have u : 0 < η / 3 := by positivity
  obtain ⟨T,pt,k⟩ := o.early n.1 a h u
  have p := pt.1
  have j : ContinuousOn (fun t => o.op (Y t)) (Icc (0:ℝ) 10) :=
    o.op.continuous.comp_continuousOn y.continuous
  have v₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), o.op (Y s) < (η/3)*T :=
    ((j 0 (by norm_num)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT (show (0:ℝ) < 10 by norm_num))).eventually
        (gt_mem_nhds (by simpa only [empty_initial o y] using mul_pos u p))
  obtain ⟨s,hs,small⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT p)).and v₁).exists
  have ps : s ∈ Ioo (0:ℝ) 10 := ⟨hs.1,hs.2.trans_le (pt.2.trans (by norm_num))⟩
  obtain ⟨V,hv,hg,H,l,k₀⟩ := o.slope n a c h y f ps u
  refine ⟨H,l,?_⟩
  intro α g b₁ K r t ht
  have t₀ := mul_nonneg e.le ht.1
  rcases le_total t T with pt'|pt'
  · have q : 0 ≤ ∫ u in (0:ℝ)..t, birth r A u :=
      intervalIntegral.integral_nonneg ht.1 (fun z _ => birth_nonneg r A z)
    linarith only [t₀,q,k α g r t ⟨ht.1,pt'⟩]
  have b := integrate r j (held_nonneg h y o ht) hv hg (k₀ α g b₁ r)
    ps.1.le ⟨hs.2.le.trans pt',ht.2⟩
  linarith only [t₀,b,small,k α g r s ⟨hs.1.le,hs.2.le⟩,
    mul_le_mul_of_nonneg_left pt' u.le]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
