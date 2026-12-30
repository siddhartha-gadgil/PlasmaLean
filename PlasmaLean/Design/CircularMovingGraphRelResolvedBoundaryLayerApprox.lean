/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularIntrinsic

/-! # One angular comparison interval for all six coefficients -/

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


/-- At fixed launch and fixed momentum cap both constants precede all six
scattering coefficients. The approximation threshold can depend on rate and time. -/
theorem phase_uniform_approx (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3),
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ᶠ n in atTop,
      Angular.Bound (t⁻¹ • (⇑((d.evolution.run n).f t) -
        angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t)) K := by
  obtain ⟨k,p,k₁⟩ := Angular.cost (q:=charges (chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss + Sensors.shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  obtain ⟨A,δ,q,H,h,u⟩ := uniform_force d₀.profile.data (magnetic_cont d₀)
  obtain ⟨τ,y,g⟩ := uniform_local_force d₀ A q
  obtain ⟨σ,s,j⟩ := small_time (4*k) zero_lt_one
  have m := self_bound (regularSlope_mem d₀)
  let η := H + Angular.size (regularSlope d₀)
  have a : 0 < η := add_pos_of_pos_of_nonneg h m.nonneg
  refine ⟨min τ σ,⟨lt_min y.1 s.1,(min_le_left ..).trans y.2⟩,(8*k+20)*η+η,by positivity,?_⟩
  intro α hp d t ht
  have ht₁ : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans ((min_le_left ..).trans y.2)⟩
  have n : 4*t*k ≤ 1 :=
    (show 4*t*k = t*(4*k) by ring).trans_le (j t ⟨ht.1.le,ht.2.trans (min_le_right ..)⟩)
  refine uniform_compare (a:=fun n => (d.evolution.run n).source)
    (f:=fun n => (d.evolution.run n).f) (κ:=d.evolution.k)
    (D:=fun n => (d.evolution.run n).D) (u:=fun n => (d.evolution.run n).u)
    (h:=d.evolution.meas) d.profile.data hp (fun n => (d.evolution.run n).full)
    d.evolution.pos d.evolution.thin k₁ p (by norm_num) (initial_mem d).1 (initial_mem d).2
    d.profile.data.law (initial_truncated d) (reaction₀_fixed d) a ht₁ n
    (I:=LaunchStress.magnetic v w Λ) ?_ ?_
  · exact (m.congr (regular_congr d₀ d)).mono (le_add_of_nonneg_left h.le)
  filter_upwards [g d] with n o s hs r hr
  have hs₁ : s ∈ Icc (0:ℝ) τ := ⟨hs.1.le,hs.2.le.trans (ht.2.trans (min_le_left ..))⟩
  let f := d.evolution.run n
  let E := Species.E (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) f.u
  let B := Species.B (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) f.D f.u
  obtain ⟨u₁,u₂⟩ := u α hp r hr _ _ (E.diff s).continuous (B.diff s).continuous (o s hs₁)
  exact ⟨u₁.mono (le_add_of_nonneg_right m.nonneg),u₂.mono (le_add_of_nonneg_right m.nonneg)⟩

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
