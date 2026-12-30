/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticExtractMesh
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveLimit

/-! # A common limiting field along the fast helium clock -/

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

/-- Use the clock of fast helium. The limiting response and the additive
field are shared by every measured solution on the subsequence. -/
theorem extract (d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (α : ℕ → Fin 6 → ℝ) (p : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R) (u : ∀ n, 0 < α n 4)
    (t : Tendsto (fun n => α n 4) atTop atTop)
    (h : Tendsto (fun n => α n 1 / α n 4) atTop (𝓝 0)) :
    ∃ a : Rates, a.k 4 = 1 ∧ ∃ J : MaxwellGroup.State, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ ∀ s > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α (φ n))), Measurement d →
        ‖normalizedElectric d (s / α (φ n) 4) -
          (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
            (fun _ => source d₀ 0) s + J)‖ ≤ η := by
  obtain ⟨a,φ,k,wc,f⟩ := resting_subsequence d₀ R (fun n => α n 4) α u p l r t h
  have z : Tendsto (fun n => α (φ n) 4 / α (φ n) 4) atTop (𝓝 1) := by
    simpa only [fun n => div_self (u (φ n)).ne'] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
  have g : (4 : Fin 6) ∉ a.lost := by
    intro m
    have D : Tendsto (fun n => α (φ n) 4 / α (φ n) 4) atTop atTop := by
      simpa using wc.diverge 4 m
    exact not_tendsto_atTop_of_tendsto_nhds z D
  have e : a.k 4 = 1 := by
    refine tendsto_nhds_unique ?_ z
    simpa using wc.finite 4 g
  obtain ⟨Y,ψ,j,c⟩ := shift_subseq d₀ R (fun n => α (φ n)) (fun n => p (φ n))
    (fun n => l (φ n)) (fun n => r (φ n))
  refine ⟨a,e,Y,φ ∘ ψ,k.comp j,fun s ps η pe => ?_⟩
  have q := half_pos pe
  filter_upwards [j.tendsto_atTop.eventually (f s ps _ q),Metric.tendsto_nhds.mp c _ q]
    with n d h
  intro v m
  rw [dist_eq_norm] at h
  rw [← dist_eq_norm]
  have c₀ := d v m
  rw [← dist_eq_norm] at c₀
  refine (dist_triangle _ _ _).trans ((add_le_add c₀ ?_).trans (show η/2 + η/2 ≤ η by linarith))
  rw [dist_eq_norm,add_sub_add_left_eq_sub]
  exact h.le

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
