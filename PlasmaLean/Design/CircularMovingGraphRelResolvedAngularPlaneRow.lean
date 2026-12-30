/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneCurrent

/-! # Pointwise reduction of the magnetic force to a launch pressure divergence -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)



include d in
theorem pressure_equation {z : Space} (h : 0 < fraction w (expand Λ (outsideRegion v)) z)
    (e : Space) :
    let Y := J.state w Λ (S (w/Λ))
    let B := magnetic v w Λ
    fieldDiv (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) z =
      ⟪Fields.cross (Y.current z) (B z),e⟫ := by
  intro Y B
  have j : z ∈ gas v w Λ := (open_fraction (region_open v Λ) d.width z).mpr h
  have m : z ∈ expand Λ (closure v.W) := subset_closure (d.initial.contained (subset_closure j))
  obtain ⟨a,c,g⟩ := d.initial.total_field z m
  have k : fieldCurl B z = Y.current z :=
    g.trans (J.physical_source (S (w/Λ)) d.width d.length z).symm
  have u : fieldDiv (fun y => row 0 (B y) e) z = -⟪Fields.cross (Y.current z) (B z),e⟫ := by
    rw [row_div (differentiableAt_const _) (a.differentiableAt one_ne_zero) c,k]
    simp [B]
  have b := d.initial.balanced z m e
  let T := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
  let U := fun y => row 0 (B y) e
  have o : DifferentiableAt ℝ T z := (row_smooth (d:=d) e).differentiable one_ne_zero z
  have v : DifferentiableAt ℝ U z :=
    (row_diff contDiffAt_const a e).differentiableAt one_ne_zero
  change fieldDiv (T + U) z = 0 at b
  have i (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
    simp [divOp,Finset.sum_add_distrib]
  change fieldDiv U z = _ at u
  rw [fieldDiv,fderiv_add o v,i,← fieldDiv,← fieldDiv,u,← sub_eq_add_neg] at b
  exact sub_eq_zero.mp b

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
