/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumGate

/-! # The weak reaction term on a dilute cap -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

def Cold (_ : BalancedPulse b W S w Λ L F hi rate) (a : Space → ℝ) : Prop :=
  ∀ z ∈ tsupport a, ∀ p, launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,2,p) ≤ coldThreshold L

theorem cold_strip (d : BalancedPulse b W S w Λ L F hi rate) :
    ∃ δ > (0:ℝ), ∀ a : Space → ℝ, tsupport a ⊆ Sensor.rim v w Λ δ → Cold d a := by
  obtain ⟨δ,q,h⟩ := low_fraction b (coldThreshold_pos L)
  exact ⟨δ,q,fun _ f z hz p => h d.profile d.width z (f hz).2 (2,p)⟩

theorem cold_source (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) (K : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
    {r : Measurement d} {t : ℝ}, Good r K t → α 2 = 0 → ∀ i : Fin 6,
      ‖reactions v.a.p b.P r.cells (trial i a h) t‖ ≤ B*t := by
  obtain ⟨R,_,u'⟩ := radius kh
  obtain ⟨A,p,q⟩ := probes ca ka
  obtain ⟨D,b₁,l,_⟩ := twice_probes ch kh
  obtain ⟨B,j,k⟩ := initial_cap d₀ r₀
  let C := A * (volume.real (closedBall (0:Space) R) * (B*D))
  have pc : 0 ≤ C := by unfold C; positivity
  refine ⟨4*C*budgetPrice (tsupport a) K L 0,mul_nonneg (by positivity)
    (budget_nonneg ..),?_⟩
  intro α d r t g e i
  have pt := g.live.1
  have sc : IsCompact (tsupport a) := ka
  obtain ⟨m,n⟩ := budget_ok g.bound sc 2 L (A:=0) (C:=0) (by simp)
  unfold reactions
  rw [Relaxation.support_integral sc.measurableSet (fun z hz => by
    rw [cell_test g.time,image_eq_zero_of_notMem_tsupport hz,zero_mul])]
  refine (norm_integral_le_of_norm_le (m.const_mul (4*C*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem sc.measurableSet,ae_restrict_of_ae (g.count e)] with z hz w₀
    by_cases m : rawCount (r.cells t z) 2 ≤ 0.6
    · have w : rawGate v.a.p (r.cells t z) = 0 := by
        have m' : (rawCount (r.cells t z) 2 - 0.6)*(0.15)⁻¹ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m) (by positivity)
        simp only [rawGate,Real.smoothTransition.zero_of_nonpos m',mul_zero,zero_mul]
      simp only [rawLaw,w,zero_mul,integral_zero,norm_zero]
      exact mul_nonneg (by positivity) (budget_pos ..)
    refine le_trans (b:=C) ?_ ?_
    · rw [cell_test g.time,norm_mul]
      refine mul_le_mul (q.value z) (Relaxation.bound_integral ?_ ?_) (norm_nonneg _) p
      · filter_upwards [species_ae (k r t z) i] with v hv
        rw [norm_mul]
        exact mul_le_mul hv (l _) (norm_nonneg _) j
      intro y hy
      rw [u' y hy,mul_zero]
    have j' : 1 ≤ 4*(t * budget (remainder r t) 2 L 0 z) := by linarith [w₀ (c z hz)]
    exact (le_mul_of_one_le_right pc j').trans_eq (by ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left n (show 0 ≤ 4*C*t by positivity)).trans_eq (by ring)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
