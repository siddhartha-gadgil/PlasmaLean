/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularNonzero

/-! # Reflection fixes the singular angular moment parallel to the launched current -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}


/-- Radial drag integrand with the inverse-cube collision frequency.
The minus sign in the physical force is applied after integration. -/
def drag (D : Matched.Seed) (a l m : ℝ) (j p : Space) :=
  (a * D.packet.f (l⁻¹ • p) * ⟪j,p⟫ / (‖p‖^3 * Collision.H m p)) • p

theorem drag_parallel (g : Invariant D.packet.f)
    (h : Integrable (drag D a l m j)) :
    ∃ r : ℝ, r • j = ∫ p, drag D a l m j p := by
  let R := (ℝ ∙ j).reflection
  have f : R j = j := (Submodule.reflection_eq_self_iff j).mpr
    (Submodule.mem_span_singleton_self j)
  have t (p : Space) : R (drag D a l m j p) = drag D a l m j (R p) := by
    have e := R.inner_map_map j p
    rw [f] at e
    have q := g (l⁻¹ • R p) (l⁻¹ • p) (by rw [norm_smul,norm_smul,R.norm_map])
    simp only [drag,map_smul,q,e,R.norm_map,Collision.H]
  apply Submodule.mem_span_singleton.mp
  apply (Submodule.reflection_eq_self_iff _).mp
  let U := R.toContinuousLinearEquiv.toContinuousLinearMap
  change U _ = _
  rw [← U.integral_comp_comm h]
  change (∫ p, R (drag D a l m j p)) = _
  simp only [t]
  exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _


theorem seed_hits (D : Matched.Seed) : ∃ v, v ≠ 0 ∧ D.packet.f v ≠ 0 := by
  let := D.prob
  have e := D.packet.eval (fun _ => 1) measurable_const
  simp only [mul_one,integral_const,probReal_univ,one_smul] at e
  by_contra! h
  have y : ∀ᵐ v : Space, v ≠ 0 := by
    rw [ae_iff]
    simp
  have k : D.packet.f =ᵐ[volume] 0 := y.mono fun v o => h v o
  exact one_ne_zero (e.symm.trans (integral_eq_zero_of_ae k))

theorem hits_axis (g : Invariant D.packet.f) (p : 0 < l) (b : j ≠ 0) :
    ∃ v, D.packet.f (l⁻¹ • v) * ⟪j,v⟫^2 ≠ 0 := by
  obtain ⟨y,k,i⟩ := seed_hits D
  have t := norm_pos_iff.mpr k
  have u := norm_pos_iff.mpr b
  let q := l * ‖y‖ / ‖j‖
  have a : 0 < q := div_pos (mul_pos p t) u
  have e : ‖l⁻¹ • (q • j)‖ = ‖y‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg a.le,Real.norm_of_nonneg (inv_pos.mpr p).le]
    unfold q
    field_simp
  refine ⟨q • j,?_⟩
  rw [g _ _ e,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact mul_ne_zero i (by positivity)

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
