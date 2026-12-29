/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxDevice
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeSupport

/-! # Regular level sets near the meridional plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

def RegularCuts (F : Plane → ℝ) (H : ℝ) : Prop :=
  ∀ q ∈ angularCell, |F q| ≤ H →
    ∃ u : ℝ, u ≠ 0 ∧ HasDerivAt (fun s => F (q.1,s)) u q.2

theorem transversal (a : PhysicalFace Ψ j) :
    ∃ H : ℝ, 0 < H ∧ RegularCuts (fun q => movedPoint Ψ j q 1) H := by
  obtain ⟨R,z,k,e⟩ := a.shape
  rw [e]
  let r := fun q : Plane => R q.1 q.2
  let F := fun q : Plane => r q * Real.sin q.2
  let D := fun q : Plane =>
    fderiv ℝ r q (0,1) * Real.sin q.2 + r q * Real.cos q.2
  have t : ContDiff ℝ 2 r := k.contDiff_R
  have c : Continuous r := t.continuous
  have d : Continuous (fderiv ℝ r) := t.continuous_fderiv (by norm_num)
  have cf : Continuous F := by unfold F; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have pos (q : Plane) (_ : q ∈ angularCell) : 0 < |F q| + |D q| := by
    have n : r q ≠ 0 := surface_axial k q
    by_cases u : Real.sin q.2 = 0
    · have v : Real.cos q.2 ≠ 0 := by
        intro l
        simpa [l,u] using Real.sin_sq_add_cos_sq q.2
      simpa [D,F,u] using abs_pos.mpr (mul_ne_zero n v)
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr (mul_ne_zero n u)) (abs_nonneg _)
  have k' : IsCompact angularCell := angularBox_compact
  obtain ⟨H,pH,h⟩ := k'.exists_forall_le' (cf.abs.add cd.abs).continuousOn pos
  refine ⟨H/2,half_pos pH,?_⟩
  intro q hq g
  change |F q| ≤ H/2 at g
  have m : D q ≠ 0 := by
    apply abs_pos.mp
    linarith [show H ≤ |F q| + |D q| from h q hq]
  refine ⟨D q,m,?_⟩
  have b : HasDerivAt (fun s : ℝ => (q.1,s)) ((0,1):Plane) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
  have l := ((t.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2 b)
  exact l.mul (Real.hasDerivAt_sin _)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
