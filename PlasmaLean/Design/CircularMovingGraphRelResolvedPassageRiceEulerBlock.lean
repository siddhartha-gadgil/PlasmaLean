/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerSelector

/-! # Compact time and momentum windows for the protected distribution -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

variable {k : Preparation}

/-- No tail estimate enters the argument. This compact set contains the
complete protected time and momentum support on the closed pulse. -/
def block (x : Zone k c 1) (i : Fin 4) :=
  tsupport (Gross.density x i) ∩ (I ×ˢ (Set.univ : Set Space))

theorem block_compact (x : Zone k c 1) (i : Fin 4) : IsCompact (block x i) :=
  (Gross.density_support x i).isCompact.inter_right (isClosed_Icc.prod isClosed_univ)

abbrev Slice := (ℝ × Space) × Space

def point (z : Slice) : Kinetic.State := (z.1.1,z.2,z.1.2)

theorem point_cont : Continuous point := by unfold point; fun_prop

theorem lsections (x : Zone k c 1) (i : Fin 4)
    {B : Set Space} {g : Kinetic.State → ℝ} (m : Continuous g) :
    (∫⁻ z in block x i ×ˢ B, ENNReal.ofReal (Gross.density x i z.1 * g (point z))) =
      ∫⁻ t in I, ∫⁻ p : Space, ∫⁻ u in B, ENNReal.ofReal (Gross.density x i (t,p) * g (t,u,p)) := by
  let f := fun z : Slice => ENNReal.ofReal (Gross.density x i z.1 * g (point z))
  have a : Measurable f := (((Gross.density_cont x i).comp continuous_fst).mul
    (m.comp point_cont)).measurable.ennreal_ofReal
  have e : Function.support (fun y => ∫⁻ u in B, f (y,u)) ⊆ tsupport (Gross.density x i) := by
    intro y h
    apply subset_tsupport _
    intro l
    exact h (by simp [f,l])
  rw [Measure.volume_eq_prod,setLIntegral_prod f a.aemeasurable,
    block,← Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
    setLIntegral_eq_of_support_subset e,Measure.volume_eq_prod,
    setLIntegral_prod _ (a.lintegral_prod_right').aemeasurable]
  simp only [Measure.restrict_univ,point,f]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
