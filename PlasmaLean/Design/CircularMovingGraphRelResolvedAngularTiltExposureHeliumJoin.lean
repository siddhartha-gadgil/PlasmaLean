/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumClock

/-! # Combine the tritium and helium bounds without a rate gap -/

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

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

theorem join {c Y K : ℝ} (g : c ∈ Ioc (0:ℝ) 1) (k : 2 ≤ Y) (a : 0 < K)
    (u : T ≤ 10) (b : T ≤ K/max 1 (α 1))
    (f : α 1 ≤ c*α 4 → Y ≤ α 4 → T < 2/α 4) :
    T ≤ max (K/c) (10*Y) / pairClock α := by
  have t : 0 < max 1 (α 1) := zero_lt_one.trans_le (le_max_left ..)
  have h : K ≤ K/c := (le_div_iff₀ g.1).mpr (mul_le_of_le_one_right a.le g.2)
  rcases le_total (α 4) (max 1 (α 1)) with i|i
  · rw [pairClock,max_eq_left i]
    exact b.trans (div_le_div_of_nonneg_right (h.trans (le_max_left ..)) t.le)
  have p := t.trans_le i
  rw [pairClock,max_eq_right i,le_div_iff₀ p]
  rcases le_total (α 4) Y with l|l
  · exact (mul_le_mul u l p.le (by norm_num)).trans (le_max_right ..)
  by_cases m : α 1 ≤ c*α 4
  · exact ((lt_div_iff₀ p).mp (f m l)).le.trans
      ((show (2:ℝ) ≤ 10*Y by linarith).trans (le_max_right ..))
  apply le_trans _ (le_max_left ..)
  rcases le_total T 0 with q|q
  · exact (mul_nonpos_of_nonpos_of_nonneg q p.le).trans (a.le.trans h)
  rw [le_div_iff₀ g.1,mul_assoc,mul_comm (α 4) c]
  exact (mul_le_mul_of_nonneg_left ((not_le.mp m).le.trans (le_max_right ..)) q).trans
    ((le_div_iff₀ t).mp b)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
