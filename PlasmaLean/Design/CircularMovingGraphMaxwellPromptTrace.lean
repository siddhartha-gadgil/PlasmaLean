/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptFace

/-! # Recovering the jump along transverse directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

namespace Face
variable {A : ℝ → Space → Space} {b : Face}

/-- A probe has the right two traces when resolving each transverse
line. On tangent lines the factor in the flux vanishes. -/
def Traces (b : Face) (A : ℝ → Space → Space) :=
  ∀ q v, 0 < ⟪b.n q,v⟫ →
    Tendsto (fun t : ℝ => A t (b.F q + t • v) - A t (b.F q - t • v))
      (𝓝[>] 0) (𝓝 (b.J q))

theorem difference (b : Face) (A : ℝ → Space → Space)
    (t s : ℝ) (θ : Ray) (q : Plane) :
    b.sample A t s θ q + b.sample A t s (-θ) q =
      faceJac b.F q * (⟪b.n q,(θ:Space)⟫ * ⟪b.J q,
      A t (b.F q + t • s • (θ:Space)) - A t (b.F q - t • s • (θ:Space))⟫) := by
  simp only [sample,grad,coe_neg_sphere,inner_neg_left,neg_neg,real_inner_smul_left,
    smul_neg,sub_neg_eq_add,inner_sub_right,smul_smul,mul_comm t]
  rw [real_inner_comm (b.n q) (θ:Space)]
  ring

theorem positive (a : b.Traces A) {s : ℝ} (p : 0 < s) (θ : Ray) (q : Plane)
    (e : 0 < ⟪b.n q,(θ:Space)⟫) :
    Tendsto (fun t => b.sample A t s θ q + b.sample A t s (-θ) q) (𝓝[>] 0)
      (𝓝 (faceJac b.F q * (|⟪b.n q,(θ:Space)⟫| * ‖b.J q‖ ^ 2))) := by
  have k := a q (s • (θ:Space)) (by rw [real_inner_smul_right]; exact mul_pos p e)
  have j := (tendsto_const_nhds (x:=b.J q)).inner (𝕜:=ℝ) k
  simp_rw [difference,abs_of_pos e]
  rw [← real_inner_self_eq_norm_sq]
  exact (j.const_mul _).const_mul _

theorem pointwise (a : b.Traces A) {s : ℝ} (p : 0 < s) (θ : Ray) (q : Plane) :
    Tendsto (fun t => b.sample A t s θ q + b.sample A t s (-θ) q) (𝓝[>] 0)
      (𝓝 (faceJac b.F q * (|⟪b.n q,(θ:Space)⟫| * ‖b.J q‖ ^ 2))) := by
  rcases lt_trichotomy 0 ⟪b.n q,(θ:Space)⟫ with e|e|e
  · exact positive a p θ q e
  · simp only [difference,← e,abs_zero,zero_mul,mul_zero]
    exact tendsto_const_nhds
  have h := positive a p (-θ) q (by rw [coe_neg_sphere,inner_neg_right]; exact neg_pos.mpr e)
  simpa only [neg_neg,coe_neg_sphere,inner_neg_right,abs_neg,
    add_comm (b.sample A _ s (-θ) q)] using h

end Face

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
