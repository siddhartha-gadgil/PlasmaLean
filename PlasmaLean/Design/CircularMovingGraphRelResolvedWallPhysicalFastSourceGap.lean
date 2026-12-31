/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceRadial

/-! # Simultaneous exponential recovery of all six source components -/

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

variable {V Z : ℝ → RelJump.Square}

theorem SourceAt.gap {A : Calibrated} {P : Parameters} {u w : Space → Cell}
    {x y : RelJump.Square} (i : SourceAt A P u x) (j : SourceAt A P w y)
    (q : PhaseBound η (fun z p => rawLaw A P (u z) p - rawLaw A P (w z) p)) :
    dist x y ≤ η := by
  obtain ⟨D,m,h⟩ := q
  let U := m.mem.toLp D
  have a : ⇑U =ᵐ[Species.ν] D := m.mem.coeFn_toLp
  refine dist_of_bound (u:=x) (v:=y) EventuallyEq.rfl EventuallyEq.rfl
    (m.congr (a.symm.trans ?_))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable U).measurable
    ((Lp.stronglyMeasurable x).measurable.sub (Lp.stronglyMeasurable y).measurable))).mpr
  filter_upwards [i,j,h,Measure.ae_ae_of_ae_prod a] with z i j h u
  filter_upwards [i,j,h,u] with p a b e u
  rw [u,e,Pi.sub_apply,a,b]

theorem Controlled.source_gap (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) (z : RadialHistory b Y V) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ Z : ℝ → RelJump.Square,
      (∀ t ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells t) (Z t)) →
      ∀ t ∈ Icc (0:ℝ) 10, dist (Z t) (V t) ≤ C * wave η t := by
  obtain ⟨H,p,B,k,l⟩ := c.envelope h y
  obtain ⟨D,q,m⟩ := raw_read b hi f
  refine ⟨H,p,D*B+1,by positivity,?_⟩
  intro η e α n v₀ K r Z i t u
  obtain ⟨X,U,x,u₀,w,w',a⟩ := l η e α n v₀ r t u
  obtain ⟨T,h,b₀⟩ := z.2.2 t u
  have eq : T = U := Lp.ext (h.trans u₀.symm)
  subst T
  have j : SourceAt v.a.p b.P (atPoint X) (Z t) := by
    filter_upwards [x,i t u] with z h l
    rwa [h]
  refine (j.gap b₀ (m w w' a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (wave_nonneg e.1.le _)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
