/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceBorel

/-! # Jointly measurable L¹ and L² states from the physical traces -/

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

theorem via_cells {X : ℝ → Total} {g : ℝ → Space → Cell}
    (m : StronglyMeasurable (Function.uncurry g))
    (j : ∀ t, ∀ᵐ z, atPoint (X t) z = g t z) : StronglyMeasurable X := by
  let : Fact ((1:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let : MeasureTheory.IsSeparable Species.ν := instIsSeparableOfCountablyGeneratedOfSFinite Species.ν
  let : SecondCountableTopology Total := Lp.SecondCountableTopology (μ:=Species.ν) (p:=1) (E:=ℝ)
  apply by_metric
  intro V
  have a : StronglyMeasurable (fun z : ℝ × Space => atPoint V z.2) :=
    (Lp.stronglyMeasurable (RelFiber.curry ENNReal.one_ne_top V)).comp_measurable measurable_snd
  have e : (fun t => dist (X t) V) = fun t => ∫ z, ‖g t z - atPoint V z‖ := by
    funext t
    rw [← (RelFiber.curry ENNReal.one_ne_top).isometry.dist_eq (X t) V,
      dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (RelFiber.curry ENNReal.one_ne_top (X t))
      (RelFiber.curry ENNReal.one_ne_top V),j t] with z u v
    change RelFiber.curry ENNReal.one_ne_top (X t) z = g t z at v
    rw [u,Pi.sub_apply,v]
    rfl
  rw [e]
  exact ((m.sub a).norm.integral_prod_right' (ν:=volume)).measurable

theorem actual_curve {K : ℝ} (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) :
    ∃ X : ℝ → Total, StronglyMeasurable X ∧ (∀ t, Population b L (X t)) ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z, atPoint (X t) z = r.cells t z := by
  let k := fun t : ℝ => max 0 (min t 10)
  have i (t : ℝ) : k t ∈ Icc 0 10 :=
    ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
  choose X a h using fun t => population_actual r n (i t)
  refine ⟨X,via_cells (g:=fun t => r.cells (k t)) ?_ a,h,?_⟩
  · exact r.traces.meas.comp_measurable
      (show Measurable (fun z : ℝ × Space => (k z.1,z.2)) by unfold k; fun_prop)
  intro t v
  have e : k t = t := by simp [k,min_eq_left v.2,max_eq_right v.1]
  simpa only [e] using a t

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
