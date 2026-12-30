/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureShift
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialSensors

/-! # Lipschitz control relative to the evolving tritium orbit -/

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

def Budget (b : Family J x (chargeUnit ε) M 10) (L : ℝ)
    {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) (K : ℝ) :=
  let r := Sensors.radial _ b.box F hi
  Angular.Cost (Rel.Mild.combined b.P (r.theta v.a.p) (r.gain v.a.p b.P))
    (charges (chargeUnit ε)) 10 (b.P.loss + shift b.P) b.P.A b.N b.Q L K

theorem budget_exists (b : Family J x (chargeUnit ε) M 10) (L : ℝ)
    {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ K ≥ (0:ℝ), Budget b L hi K :=
  Angular.cost (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)

theorem witness_collision (k : Budget b L hi K) (p : 0 ≤ K)
    (h : 0 < γ) (u : 0 ≤ y) (hs : s ∈ Icc (0:ℝ) 1)
    (d : BalancedPulse b W S w Λ L F hi (clock y)) (n : ℕ)
    (a : MemLp (⇑((d.evolution.run n).f s)) 2 Species.ν)
    (c : Truncated L ((d.evolution.run n).f s))
    (l : Angular.Bound (y⁻¹ • X (y*(s+γ))) η) :
    let f := (d.evolution.run n).f
    let C := scattering d₀ (moving d₀ y (s+γ))
    let Z := Angular.size (Angular.discrepancy f (witness d₀ y X γ) s)
    Angular.Bound (collision (d.evolution.run n).source s (f s) - C)
      (K*Z + 2*K*η) := by
  intro f C Z
  have v := mul_nonneg u (add_nonneg hs.1 h.le)
  have e := orbit_input d₀ v
  have m := (orbit_seed d₀ v).sensors
  unfold C Z
  rw [Angular.discrepancy,witness_eval _ h hs,corrected,moving_eq]
  exact Angular.Cost.feedback k p _ a e.mem c e.truncated
    (collision_fixed _ m _ _ _) ((zero_bound l.nonneg).congr (by
      rw [← sub_self (orbit d₀ (y*(s+γ)))]
      exact EventuallyEq.rfl.sub e.ae.symm)) l


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
