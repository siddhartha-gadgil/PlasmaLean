/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedDecay

/-! # No limiting detector with a common live band has constant energy -/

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

namespace Sampling

variable {H : ℝ → MaxwellGroup.State} {U : Set Space} {E : Space}

theorem nonflat (d₀ : BalancedPulse b W S w Λ L F hi rate) (a : Rates)
    (j : a.k 4 = 1) (Y : MaxwellGroup.State) (Q : Energy)
    (l : ∃ E : Space, ‖E‖ = 1 ∧ ∀ X, ‖Sensor.probe U E X‖^2 ≤ Q X X)
    (k : ∀ e : Space, ‖e‖ = 1 → ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950 * n) • Sensor.probe U e (packetWave d₀ (-(n:ℝ)))) atTop (𝓝 0)) :
    ¬∃ c : ℝ, ∀ m : ℕ,
      let A := prompt a d₀ (sampleTime m) + Y
      Q A A = c := by
  rintro ⟨c,r⟩
  obtain ⟨E,p,g⟩ := l
  apply k E p
  let Z := a.restSlow (chargeUnit ε) L (source d₀ 0) + Y
  let P := read (chargeUnit ε) L (pick time) (source d₀ 0)
  let W := read (chargeUnit ε) L (pick square) (source d₀ 0)
  apply decay Q Z P W (packet_analytic d₀) c _ g (freq_pos _)
  intro m
  let s := sampleTime m
  have q := formula a d₀ j (sampleTime_pos m)
  have i : (s^2/2) • Z + s • P - W + packetWave d₀ s =
      (s^2/2) • (prompt a d₀ s + Y) := by
    unfold Z P W s
    rw [smul_add,smul_add,q]
    abel

  change Q ((s^2/2) • Z + s • P - W + packetWave d₀ s)
    ((s^2/2) • Z + s • P - W + packetWave d₀ s) = s^4/4*c
  have b : Q (prompt a d₀ s + Y) (prompt a d₀ s + Y) = c := r m
  rw [i,map_smul,map_smul]
  change (s^2/2) • (s^2/2) • Q (prompt a d₀ s + Y) (prompt a d₀ s + Y) = s^4/4*c
  rw [b,smul_eq_mul,smul_eq_mul]
  ring

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
