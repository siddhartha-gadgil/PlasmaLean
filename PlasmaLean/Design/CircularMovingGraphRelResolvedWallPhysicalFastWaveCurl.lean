/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGauss
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionStatic

/-! # The Maxwell generator of the matched launch -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- A stationary constant forcing identifies the generator even when the
initial magnetic field does not have compact support. -/
theorem graph_of_hold (h : ∀ r ≥ (0:ℝ), forced U (fun _ => -V) r = U) :
    Graph U V := by
  apply graph_of_tests
  intro φ
  have a := MaxwellGroup.weak U (g:=fun _ => -V) continuous_const (schwartz_graph φ) 1
  have b : (fun _ : ℝ => inner ℂ U (φ.toLp 2 volume)) =ᶠ[𝓝 1]
      (fun s => inner ℂ (forced U (fun _ => -V) s) (φ.toLp 2 volume)) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s hs
    rw [h s (le_of_lt hs)]
  have z := (a.congr_of_eventuallyEq b).unique (hasDerivAt_const 1 _)
  rw [h _ zero_le_one,inner_neg_left] at z
  apply (starRingEnd ℂ).injective
  rw [map_add,inner_conj_symm,inner_conj_symm,map_zero]
  linear_combination -z

theorem translate_graph (a : Graph U V) (y : Space) :
    Graph (MaxwellGroup.Kernel.moved y U) (MaxwellGroup.Kernel.moved y V) := by
  filter_upwards [a,MaxwellGroup.Kernel.moved_transform y U,
    MaxwellGroup.Kernel.moved_transform y V] with ξ i j h
  rw [j,h,i,map_smul]

theorem launch_graph (d : Loaded b W S w Λ) :
    ∃ V : MaxwellGroup.State, Graph (field v d.width d.length) V ∧
      ∀ᵐ z, V z = injection (fieldCurl (Traces.physical v w Λ) z) := by
  have p : ContDiff ℝ 1 (Traces.physical v w Λ) := (physical_smooth v d.width d.length).of_le
    (by simp)
  have c := p.continuous_fderiv one_ne_zero
  have g : Continuous (fieldCurl (Traces.physical v w Λ)) := by
    unfold fieldCurl curlOp
    fun_prop
  have m : MemLp (injection ∘ fieldCurl (Traces.physical v w Λ)) 2 volume := by
    apply (injection.continuous.comp g).memLp_of_hasCompactSupport
    apply HasCompactSupport.intro (compact_enclosure v w d.length)
    intro a h
    have z := physical_off d.width d.length u (fun j => h (faces_subset j))
    rw [Function.comp_apply,z,map_zero]
  refine ⟨m.toLp _,graph_of_hold ?_,m.coeFn_toLp⟩
  exact fun _ ht => Onset.stationary p (field_ae v d.width d.length) m.coeFn_toLp ht

theorem launch_parity (d : Loaded b W S w Λ) :
    Kirchhoff.reverse (field v d.width d.length) = -field v d.width d.length := by
  let E := field v d.width d.length
  apply Lp.ext
  filter_upwards [reverse_ae E,Lp.coeFn_neg E,field_ae v d.width d.length] with z h i j
  rw [show field v d.width d.length = E from rfl,h,i,Pi.neg_apply,
    show E z = _ from j]
  ext l
  fin_cases l <;> simp [Kirchhoff.parity,MaxwellGroup.magnetic]

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
