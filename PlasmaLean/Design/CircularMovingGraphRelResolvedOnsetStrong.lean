/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetDamping

/-! # Strong convergence of velocity moments by two dominated convergences -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

theorem norm_squared (A : MaxwellGroup.State) : ‖A‖^2 = ∫ x, ‖A x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem moment_limit {g : ℝ → Space → Fiber} {b : Space → ℝ}
    (m : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (g t) volume)
    (a : MemLp b 2 volume) (h : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖g t x‖ ≤ b x)
    (u : ∀ x, Tendsto (fun t => g t x) (𝓝[>] 0) (𝓝 (g 0 x))) :
    ∃ U : ℝ → MaxwellGroup.State, (∀ t : ℝ, 0 ≤ t → ⇑(U t) =ᵐ[volume] g t) ∧
      Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := by
  have p (t : ℝ) (pt : 0 ≤ t) : MemLp (g t) 2 volume :=
    a.mono' (m _ pt) (ae_of_all _ (h _ pt))
  let U (t : ℝ) : MaxwellGroup.State :=
    if pt : 0 ≤ t then (p t pt).toLp _ else 0
  have e (t : ℝ) (pt : 0 ≤ t) : ⇑(U t) =ᵐ[volume] g t := by
    simp only [U,dite_eq_left pt]
    exact (p t pt).coeFn_toLp
  refine ⟨U,e,?_⟩
  have d : Tendsto (fun t => ∫ x, ‖g t x - g 0 x‖^2) (𝓝[>] 0)
      (𝓝 (∫ _ : Space, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4*(b x)^2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((m t (le_of_lt ht)).sub (m 0 le_rfl)).norm.pow _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (h t (le_of_lt ht) x) (h _ le_rfl x))) 2).trans_eq (by ring)
    · exact ((memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a).const_mul 4 |>.congr (by
        filter_upwards with x
        simp)
    apply ae_of_all
    intro x
    simpa using ((u x).sub_const (g 0 x)).norm.pow 2
  rw [integral_zero] at d
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have c := d.sqrt
  rw [Real.sqrt_zero] at c
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have j : (∫ x, ‖g t x - g 0 x‖^2) = ‖U t - U 0‖^2 := by
    rw [norm_squared]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U t) (U 0),e t (le_of_lt ht),e 0 le_rfl] with x r s z
    rw [r,Pi.sub_apply,s,z]
  rw [j,Real.sqrt_sq (norm_nonneg _)]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
