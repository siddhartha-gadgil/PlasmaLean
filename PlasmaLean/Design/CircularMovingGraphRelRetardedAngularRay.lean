/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularNormal

/-! # Angular collisions on retarded rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric RelJump
open Average (Spacetime)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}
    {rate : Fin 6 → ℝ → ℝ}

theorem ray_adjoint (pm : ∀ i, 0 < m i) (e : Smooth b) (h : ∀ i, Measurable (rate i))
    (ck : ContDiff ℝ 1 k) (hk : HasCompactSupport k)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) (δ t s : ℝ) (w : Ray) :
    let G := eval (rayTest k t w (multiplier m b w)) s
    Integrable (fun z => (multi h δ).generator 1 δ f z * G z) ν ∧
    moment (rayTest k t w (multiplier m b w)) s ((multi h δ).generator 1 δ f) =
    ∫ z, f z * ((t-s) * k (z.1-(t-s) • (w:Space)) *
      AngleTest.operator (normal m b z.2.1 w) z.2.2 (rate z.2.1 ‖z.2.2‖) δ) ∂ν := by
  intro G
  let A := fun z : Fin 6 × Space => normal m b z.1 w z.2
  have c : Continuous A := continuous_prod_of_discrete_left.mpr fun i => (normal_slot pm e w i).continuous
  have cg : Continuous G := by
    change Continuous (fun z : Phase => (t-s) * k (z.1-(t-s) • (w:Space)) * A z.2)
    fun_prop
  obtain ⟨B,d⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space) L)).exists_bound_of_continuousOn
    c.continuousOn
  obtain ⟨D,j⟩ := hk.exists_bound_of_continuous ck.continuous
  have bd (z : Phase) (u : z.2.2 ∈ closedBall 0 L) : ‖G z‖ ≤ ‖t-s‖ * D * B := by
    change ‖(t-s) * k (z.1-(t-s) • (w:Space)) * A z.2‖ ≤ _
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (j _) (norm_nonneg _)) (d z.2 ⟨mem_univ _,u⟩)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (j 0)))
  obtain ⟨i,a⟩ := adjoint_closed h δ off cg bd
  refine ⟨i,a.trans (integral_congr_ae (ae_of_all _ fun z => ?_))⟩
  simp only [G,eval,rayTest,multiplier,AngleTest.operator,← Finset.mul_sum]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
