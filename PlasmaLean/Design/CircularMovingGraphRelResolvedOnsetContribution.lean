/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetVelocity

/-! # A common moment bound for each nonconstant angular sector -/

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

def contribution (Z : Zone a c 1) (q : ℝ) (Y : Data) (k : Mode)
    (β : Fin 6 → ℝ) (t : ℝ) (x : Space) (p : Species.Momentum) :=
  (decayRate (β p.1 / ‖p.2‖^3) t * piece Z q Y k p.1 x p.2) •
    Species.weight masses (charges q) p

variable {β' : Fin 6 → ℝ}

include l

theorem contribution_meas (k : Mode) (β' : Fin 6 → ℝ) (t : ℝ) :
    Measurable (Function.uncurry (contribution Z q Y k β' t)) := by
  have c : Continuous (fun y : Fin 6 × (Space × Space) => piece Z q Y k y.1 y.2.1 y.2.2) :=
    continuous_prod_of_discrete_left.mpr (fun i => (piece_smooth l k i).continuous)
  have g : Continuous (fun y : Species.Phase => piece Z q Y k y.2.1 y.1 y.2.2) :=
    c.comp (f:=fun y : Species.Phase => (y.2.1,(y.1,y.2.2)))
      (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have m : Measurable β' := measurable_of_countable _
  have d : Measurable (fun p : Species.Phase => decayRate (β' p.2.1 / ‖p.2.2‖^3) t) := by
    have r := (m.comp (show Measurable (fun p : Species.Phase => p.2.1) from measurable_snd.fst)).div
      ((show Measurable (fun p : Species.Phase => p.2.2) from measurable_snd.snd).norm.pow_const 3)
    by_cases h : t = 0
    · simp only [decayRate,ite_eq_left h]
      exact r.neg
    simp only [decayRate,ite_eq_right h]
    exact measurable_const.mul ((r.neg.mul measurable_const).exp.sub measurable_const)
  exact (d.mul g.measurable).smul ((Species.weight_cont masses (charges q) masses_pos).measurable.comp
    measurable_snd)

theorem contribution_bound (nk : k ≠ .scalar) (pβ : ∀ i, 0 ≤ β' i) :
    ∃ g : Species.Momentum → ℝ, Integrable g Species.μ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x p, ‖contribution Z q Y k β' t x p‖ ≤ g p := by
  obtain ⟨B,p,j⟩ := piece_linear l
  obtain ⟨_,_,h⟩ := piece_ball l
  let C := ‖β'‖ * B * ‖charges q‖
  refine ⟨_,(integrable_inverse R).const_mul C,?_⟩
  intro t u x m
  by_cases e : piece Z q Y k m.1 x m.2 = 0
  · rw [contribution,e,mul_zero,zero_smul,norm_zero]
    apply mul_nonneg (by unfold C; positivity)
    exact indicator_nonneg (fun _ _ => by positivity) _
  have d : m.2 ∈ ball (0:Space) (4*(|R|+1)) :=
    mem_ball_zero_iff.mpr (by linarith [(h _ _ _ _ e).2,le_abs_self R,abs_nonneg R])
  have g := inverse_bound (pβ m.1) (norm_nonneg _) (j k nk m.1 x m.2) u
  have v := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm β' m.1))
  rw [contribution,norm_smul,Real.norm_eq_abs,RelBackground.part,indicator_of_mem d]
  refine (mul_le_mul g (Species.weight_norm masses _ masses_pos m) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (pβ _) p.le) (by positivity))).trans ?_
  unfold C
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v p.le) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
