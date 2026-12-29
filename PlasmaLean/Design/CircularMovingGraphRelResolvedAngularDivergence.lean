/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularVirial

/-! # Vanishing current would give solenoidal compact stress rows -/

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


include d

theorem row_divergence (h : ∀ z, (J.state w Λ (S (w/Λ))).current z = 0)
    (e z : Space) :
    fieldDiv (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) z = 0 := by
  by_cases j : z ∈ closure (gas v w Λ)
  · have m : z ∈ expand Λ (closure v.W) := subset_closure (d.initial.contained j)
    let Y := magnetic v w Λ
    obtain ⟨a,c,g⟩ := d.initial.total_field z m
    have k : fieldCurl Y z = 0 :=
      g.trans ((J.physical_source (S (w/Λ)) d.width d.length z).symm.trans (h z))
    have u : fieldDiv (fun y => row 0 (Y y) e) z = 0 := by
      rw [row_div (differentiableAt_const _) (a.differentiableAt one_ne_zero) c,k]
      have q (B : Space) : Fields.cross 0 B = 0 := by ext i; fin_cases i <;> simp [Fields.cross,crossProduct]
      simp [q]

    have b := d.initial.balanced z m e
    let T := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let U := fun y => row 0 (Y y) e
    have o : DifferentiableAt ℝ T z := (row_smooth (d:=d) e).differentiable one_ne_zero z
    have v : DifferentiableAt ℝ U z :=
      (row_diff contDiffAt_const a e).differentiableAt one_ne_zero
    change fieldDiv (T + U) z = 0 at b
    have i (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
      simp [divOp,Finset.sum_add_distrib]
    change fieldDiv U z = 0 at u
    rw [fieldDiv,fderiv_add o v,i,← fieldDiv,← fieldDiv,u,add_zero] at b
    exact b
  exact fieldDiv_vanish isClosed_closure
    (fun y m => row_off (d:=d) e y (fun n => m (subset_closure n))) z j

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
