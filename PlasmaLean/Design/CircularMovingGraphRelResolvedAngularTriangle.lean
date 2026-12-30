/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBound

/-! # The angular response on the closed triangle of normalized nonnegative rates -/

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



def triangle := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p | p.1 + p.2 ≤ 1}

theorem compact_triangle : IsCompact triangle :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

def simplexSlope (s t : ℝ) :=
  s • scatter d.profile.data 0 + t • scatter d.profile.data 2 + (1-s-t) • intercept d

theorem simplexSlope_cont : Continuous (fun p : ℝ × ℝ => simplexSlope d p.1 p.2) := by
  unfold simplexSlope
  fun_prop

theorem simplexSlope_interior {s t : ℝ} (i : 0 < 1-s-t) :
    simplexSlope d s t = (1-s-t) • affine d (s/(1-s-t)) (t/(1-s-t)) := by
  rw [simplexSlope,affine,smul_add,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ i.ne',mul_div_cancel₀ _ i.ne']

theorem simplexSlope_edge {s t : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (i : s+t = 1) :
    simplexSlope d s t ≠ 0 := by
  have m := coefficients_pos d
  obtain ⟨_,_,_,a,b⟩ := m
  have e : ⟪simplexSlope d s t,current₀ d⟫ < 0 := by
    rw [simplexSlope,show 1-s-t = 0 by linarith,zero_smul,add_zero,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    rcases p.eq_or_lt with h | h
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos p a.le)
        (mul_neg_of_pos_of_neg (by linarith) b)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h a)
      (mul_nonpos_of_nonneg_of_nonpos q b.le)
  intro h
  rw [h,inner_zero_left] at e
  exact lt_irrefl _ e

theorem simplexSlope_ne (u : ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), affine d s t ≠ 0)
    (z : ℝ × ℝ) (i : z ∈ triangle) : simplexSlope d z.1 z.2 ≠ 0 := by
  obtain ⟨⟨p,q⟩,m⟩ := i
  change z.1 + z.2 ≤ 1 at m
  rcases m.eq_or_lt with g | g
  · exact simplexSlope_edge d p.1 q.1 g
  have v : 0 < 1-z.1-z.2 := by linarith
  rw [simplexSlope_interior d v]
  exact smul_ne_zero v.ne' (u _ (div_nonneg p.1 v.le) _ (div_nonneg q.1 v.le))

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
