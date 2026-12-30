/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDominated

/-! # Transferring the occupation flux to a volume derivative -/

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

variable {B : Set Space} {χ : ℕ → Space → ℝ} {U : Transition.Jet Kinetic.State}

theorem Window.flow_limit (l : Window A B χ) (a : Cuts.Regular A)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : B ⊆ protectedSI v W w Λ) (g : B ⊆ D)
    (m : U ∈ tests r.system i) :
    Tendsto (fun n => ∫ s, flow i (χ n) U s ∂Kinetic.occupied D r.system i 0 10) atTop
      (𝓝 (-(∫ t in block x i, ∫ x' in A, Gross.density x i t * gradientRead U i (t,x')))) := by
  have k := block_compact x i
  have c : Continuous (fun z : Slice => Gross.density x i z.1) :=
    (Gross.density_cont x i).comp continuous_fst
  apply (l.integral_limit a k (c.mul (gradientRead_cont m))).neg.congr'
  filter_upwards with n
  have f := flow_cont m (l.smooth n)
  have z (s : Kinetic.State) (b : s.2.1 ∉ B) : flow i (χ n) U s = 0 := by
    simp [flow,(l.vanishes n s.2.1 b).2]
  erw [local_integral r h reg l.compact q g f z
    (flow_int reg m (l.smooth n) (l.bounded n)).2,
    slice_integral k l.compact (c.mul (f.comp point_cont)),
    slice_integral k l.compact ((c.mul (gradientRead_cont m)).mul
      ((l.smooth n).continuous.comp continuous_snd)),← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.mul_apply,Function.comp_apply,mul_assoc,integral_const_mul,l.parts m n,mul_neg]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
