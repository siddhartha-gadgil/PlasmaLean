/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeDatum

/-! # Paired comparisons for nonlinear observables through the initial layer -/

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

def Along (X U : Total) (η : ℝ) := Bound (⇑(erase X) - ⇑(erase U)) η

theorem Along.regular {g : Species.Phase → ℝ}
    (m : Bound ((Mild.marked slots).indicator (f-g)) η)
    (j : ⇑X =ᵐ[Species.ν] f) (l : ⇑U =ᵐ[Species.ν] g) : Along X U η := by
  apply m.congr
  filter_upwards [j,l,erase_eq X,erase_eq U] with p i k a b
  rw [Pi.sub_apply,a,b,i,k]
  by_cases h : p.2.1 = 5 <;> simp [Mild.marked,slots,h]

theorem Along.actual {t : ℝ} {b₀ : Species.Phase → ℝ} (m : Bound ((Mild.marked slots).indicator (f - b₀)) η)
    (j : ∀ᵐ z, ∀ᵐ w ∂Species.μ, f (z,w) = r.cells t z w)
    (k : ∀ᵐ z, atPoint X z = r.cells t z)
    (l : ⇑U =ᵐ[Species.ν] b₀) :
    Along X U η := by
  let V := m.mem.toLp _
  have e : ⇑V =ᵐ[Species.ν] (Mild.marked slots).indicator (f - b₀) := m.mem.coeFn_toLp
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


/-- Actual, radial, free angular, and radial launch states, respectively.
On the short time interval the two dynamical solutions are paired with
their own initial approximations. At later times the two rapidly damped
states are paired with their isotropic counterparts. -/
structure Comparison (r : Physical d L hi α K) (Y : ℝ → RelJump.Square)
    (t η B : ℝ) (X U A Z : Total) : Prop where
  actual : ∀ᵐ z, atPoint X z = r.cells t z
  radial : ⇑U =ᵐ[Species.ν] ⇑(Y t)
  angular : ⇑A =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ))) α t
  initial : ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))
  vessel : Population b L X
  core : Population b L U
  free : Population b L A
  launch : Population b L Z
  pairs : (t ≤ η ∧ Along X A (min t η * B) ∧ Along U Z (min t η * B)) ∨
    (Along X U (min t η * B) ∧ Along A Z (min t η * B))

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
