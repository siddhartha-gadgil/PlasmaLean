/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureDefect

/-! # Uniform strong comparison at fixed accumulated tritium rotation -/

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


namespace Exposure


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

def charge (K : ℝ) := 8*K+23

theorem compare_scaled (h : Trial X) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (m : Consistent d₀ X T η) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (clock y)} {n : ℕ}
    (a : Prepared d₀ X T η γ t d n)
    (i : Angular.size (Angular.discrepancy (d.evolution.run n).f (witness d₀ y X γ) 0) ≤ t*η)
    (z : Angular.Bound (corrected d₀ y X (t+γ) - corrected d₀ y X t) (t*η))
    (r : 4*t*K ≤ 1) :
    Angular.Bound (y • (⇑((d.evolution.run n).f t) - moving d₀ y t) - X (y*t))
      (T * charge K * η) := by
  have c := pulse_compare (d.evolution.run n).full (d.evolution.pos n)
    (witness_smooth d₀ h.toProfile g q.le) (witness_compact d₀ h.toProfile g)
    p (by positivity : 0 ≤ (2*K+5)*η) r ⟨pt.1.le,pt.2.trans (by norm_num)⟩
    (estimate d₀ h.toProfile k p m q pt g l a)
  let f := (d.evolution.run n).f
  change Angular.Bound (Angular.discrepancy f (witness d₀ y X γ) t) _ at c
  rw [Angular.discrepancy,witness_eval _ g (Ioc_subset_Icc_self pt)] at c
  have j := ((c.mono (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num))
    le_rfl)).add z).smul y
  rw [sub_add_sub_cancel,corrected,← sub_sub,smul_sub,smul_inv_smul₀ q.ne',abs_of_pos q] at j
  refine j.mono ?_
  have u := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right g.le) q.le) l
  have v : 0 ≤ charge K := by unfold charge; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u v) e.le)
  unfold charge
  ring


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
