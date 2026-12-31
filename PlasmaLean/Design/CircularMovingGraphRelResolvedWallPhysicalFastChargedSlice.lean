/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedFrame

/-! # Strong convergence on the same joint phase-space representatives -/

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
variable {K : ℝ} {r : Physical d L hi α K} {f : Species.Phase → ℝ} {X U : Total}

theorem restrict_error {t : ℝ} (m : Bound ((Mild.marked slots).indicator (f - ⇑(Y t))) η)
    (j : ∀ᵐ z, ∀ᵐ w ∂Species.μ, f (z,w) = r.cells t z w)
    (k : ∀ᵐ z, atPoint X z = r.cells t z)
    (l : ⇑U =ᵐ[Species.ν] ⇑(Y t)) :
    Bound (⇑(erase X) - ⇑(erase U)) η := by
  let V := m.mem.toLp _
  have e : ⇑V =ᵐ[Species.ν] (Mild.marked slots).indicator (f - ⇑(Y t)) := m.mem.coeFn_toLp
  refine m.congr (e.symm.trans ?_)
  have n := (Lp.stronglyMeasurable (erase X)).measurable.sub
    (Lp.stronglyMeasurable (erase U)).measurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable V).measurable n)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod e,Measure.ae_ae_of_ae_prod l,k,j,
    RelFiber.curry_ae ENNReal.one_ne_top X,Measure.ae_ae_of_ae_prod (erase_eq X),
    Measure.ae_ae_of_ae_prod (erase_eq U)] with z a g y i u v w
  filter_upwards [a,g,i,u,v,w] with p t₀ q i j b l
  change atPoint X z p = X (z,p) at j
  rw [Pi.sub_apply,b,l,t₀,q,← j,y,← i]
  by_cases h : p.1 = 5 <;> simp [Mild.marked,slots,h]

theorem Controlled.slices (c : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ), ∃ X U : Total,
      r.Frame t (⇑X) ∧ MemLp (⇑X) 2 Species.ν ∧ Truncated L X ∧
      (∀ᵐ z, atPoint X z = r.cells t z) ∧ ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L U ∧
      Bound (⇑(erase X) - ⇑(erase U)) η := by
  obtain ⟨H,l,w⟩ := c.strong y p e
  refine ⟨H,l,?_⟩
  intro α n k K r t u
  have p₀ : t ∈ Ioc (0:ℝ) 10 := ⟨p.1.trans_le u.1,u.2⟩
  obtain ⟨X,f,m,c₀,b⟩ := frame r n (Ioc_subset_Icc_self p₀)
  obtain ⟨U,i,j⟩ := h.total y p₀
  obtain ⟨_,s,q⟩ := w α n k r t u
  exact ⟨X,U,f,m,c₀,b,i,j,restrict_error s q b i⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
