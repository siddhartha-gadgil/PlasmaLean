/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLaunch

/-! # The exact finite-step and limiting angular histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


/-- Damping on an individual sector, at a radius-dependent frequency. -/
def evolve (f : Space → ℝ) (σ : Mode → ℝ → ℝ) (t : ℝ) (p : Space) :=
  ∑ k, Real.exp (-σ k ‖p‖ * t) * part k f p

def jumpTrace (f : Space → ℝ) (ν : ℝ → ℝ) (γ : ℝ) :=
  evolve f (fun k r => rate k (ν r) γ)

def limitTrace (f : Space → ℝ) (ν : ℝ → ℝ) :=
  evolve f (fun k r => level k*ν r)

theorem evolve_zero (f : Space → ℝ) (σ : Mode → ℝ → ℝ) (p : Space) :
    evolve f σ 0 p = f p := by simp only [evolve,mul_zero,Real.exp_zero,one_mul,assemble]

theorem layer_eq (f : Space → ℝ) (ν : ℝ → ℝ) (t : ℝ) (p : Space) :
    limitTrace f ν t p =
      part .scalar f p +
      Real.exp (-(2*ν ‖p‖)*t)*part .dipole f p +
      Real.exp (-(6*ν ‖p‖)*t)*(part .diagonal f p+part .mixed f p) := by
  rw [limitTrace,evolve,sum_four]
  simp only [level,zero_mul,neg_zero,Real.exp_zero,one_mul]
  ring

theorem step_limit {ν : ℝ → ℝ} (p : Space) (n : 0 ≤ ν ‖p‖) (t : ℝ) :
    Tendsto (fun γ => jumpTrace f ν γ t p) (𝓝[>] (0:ℝ)) (𝓝 (limitTrace f ν t p)) := by
  unfold jumpTrace limitTrace evolve
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (((rate_limit k n).neg.mul_const t).rexp.mul_const (part k f p))

theorem average_evolve (h : Split f) (σ : Mode → ℝ → ℝ) (θ t : ℝ) (p : Space) :
    average θ (evolve f σ t) p =
      ∑ k, Real.exp (-σ k ‖p‖ * t) * (eigen θ k*part k f p) := by
  unfold average evolve
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (h k).eigenvalue,average]
  have i (j : Turn) : ‖Bath.turn θ j p‖ = ‖p‖ := (turnLinear θ j).norm_map p
  simp only [i,← Finset.mul_sum,mul_div_assoc]

theorem step_ode (h : Split f) (ν : ℝ → ℝ) (γ t : ℝ) (p : Space) :
    HasDerivAt (fun s => jumpTrace f ν γ s p)
      (Bath.AngleTest.operator (jumpTrace f ν γ t) p (ν ‖p‖) γ) t := by
  let R (k : Mode) := rate k (ν ‖p‖) γ
  have u (k : Mode) :
      HasDerivAt (fun s => Real.exp (-R k*s)*part k f p)
        (Real.exp (-R k*t) * (-R k) * part k f p) t := by
    simpa only [mul_one,id_eq] using
      (((hasDerivAt_id' t).const_mul (-R k)).exp.mul_const (part k f p))
  have e : Bath.AngleTest.operator (jumpTrace f ν γ t) p (ν ‖p‖) γ =
      ∑ k, Real.exp (-R k*t) * (-R k) * part k f p := by
    change (average _ _ _ - _)/γ = _
    rw [jumpTrace,average_evolve h,evolve,← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold R rate
    ring
  rw [e]
  unfold jumpTrace evolve
  apply HasDerivAt.fun_sum
  exact fun k _ => u k

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
