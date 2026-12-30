/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMaxwellProfile

/-! # Uniform control of the bounded dipole terms at fixed tritium exposure -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable {R y η : ℝ} {Q : ℝ → ℝ}

theorem Band.pair (j : Band R Q y α) : α 0 + α 2 ≤ 1 + 2 * |R| := by
  linarith only [j.left,j.right,le_abs_self R]

theorem bounded_near (R : ℝ) (Q : ℝ → ℝ) (p : 0 < s) (e : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ α : Fin 6 → ℝ, Band R Q y α → ∀ t ∈ Ioc (0:ℝ) (s/y),
      ‖free (s/y-t) ((y*t) • pulseSlope d₀.profile.data α t) -
        (y*t) • pulseSlope d₀.profile.data α 0‖ ≤ η := by
  let D := 1 + 2*|R|
  have d : 0 < D := by unfold D; positivity
  obtain ⟨c,q,g⟩ := pulseSlope_near d₀.profile.data
    (show 0 < η/(s*D) by positivity)
  have u := (tendsto_const_nhds (x:=(1+D)*s)).div_atTop
    (tendsto_id : Tendsto (fun y:ℝ => y) atTop atTop)
  filter_upwards [eventually_gt_atTop (0:ℝ),u.eventually (gt_mem_nhds q)] with y a b α j t ht
  have l : (1+α 0+α 2)*(s/y) ≤ c := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 1+α 0+α 2 ≤ 1+D by rw [add_assoc]; exact add_le_add_right j.pair _)
      p.le) a.le).trans (le_of_lt b)
  have k := g α j.pos _ (div_pos p a) l t ht
  have m := profile_maps s a (Ioc_subset_Icc_self ht)
  rw [free_smul,← smul_sub,norm_smul,Real.norm_of_nonneg m.1]
  have z := mul_le_mul_of_nonneg_left j.pair (by positivity : 0 ≤ η/(s*D))
  refine (mul_le_mul m.2 (k.trans z) (norm_nonneg _) p.le).trans_eq ?_
  change s * (η/(s*D)*D) = η
  field_simp

end Mixed

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
