/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceScale

/-! # Every dilute band detects a Lorentz force in every direction -/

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
theorem pressure_positive {e : Space} (n : ‖e‖ = 1) (z : Space) :
    8.64 * gasFraction v w Λ z ≤ ⟪pRow (J.state w Λ (S (w/Λ))) e z,e⟫ := by
  have r : 0 ≤ gasFraction v w Λ z :=
    (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  rcases r.eq_or_lt with h | h
  · obtain ⟨_,_,k⟩ := row_norm_bound d n
    have i := (k z).1
    rw [← h,mul_zero] at i ⊢
    rw [norm_le_zero_iff.mp i,inner_zero_left]
  have u := launch_trace_lower d z
  have j := (d.profile.data.prepared z).physical
  have i := (initial_scale d z).1
  have q := ShapeBound.lower j i n
  simp only [pRow,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,n,
    one_pow,mul_one]
  linarith only [u,q]

theorem simple_weights (p : 0 < δ) :
    Weights (fun _ => 1) (fun _ => 0) δ := by
  refine ⟨p,continuousOn_const,continuousOn_const,fun _ _ => zero_lt_one,
    fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_const,?_,?_⟩ <;> simp

include d in
/-- Magnetic force cannot be zero in any fixed component on the whole
low-density strip. This statement uses neither reaction nor scattering. -/
theorem force_occurs {e : Space} (n : ‖e‖ = 1) (p : 0 < δ) :
    ∃ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      ⟪Fields.cross ((J.state w Λ (S (w/Λ))).current z) (magnetic v w Λ z), e⟫ ≠ 0 := by
  intro h
  obtain ⟨o,y,j⟩ := plane_region v d.length
  obtain ⟨C,c,k⟩ := row_norm_bound d n
  obtain ⟨cj,kj,dj,zj⟩ := launch_current (d:=d) 0
  have u := (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mp h
  refine exclude w d.width _ o y j e n (simple_weights p) (row_smooth (d:=d) e)
    (row_smooth (d:=d) e) cj kj dj zj (a:=8.64) (by norm_num) c p ?_ ?_
  · intro z _
    have g := (k z).1
    have a := pressure_positive (d:=d) n z
    rw [pRow_eq d] at g a
    rw [mul_one,one_smul,zero_smul,sub_zero]
    exact ⟨g,g,a⟩
  filter_upwards [u] with z q
  intro i
  have l := not_not.mp (q i)
  rw [pressure_equation (d:=d) i.1 e,l]
  simp

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
