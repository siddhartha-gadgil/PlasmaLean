/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltControlled

/-! # Absolute integrability of the finite angular generator against a ray test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

theorem rotation_int (pm : ∀ i, 0 < m i) (e : Smooth b)
    (h : ∀ i, Measurable (rate i)) (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K)
    {g : Total} (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (δ t s : ℝ) (w : Ray) :
    Integrable (fun z => g z * rotation m rate δ b K t s w z) ν := by
  let G := eval (rayTest K t w (multiplier m b w)) s
  let A := fun z : Fin 6 × Space => normal m b z.1 w z.2
  have c : Continuous A := continuous_prod_of_discrete_left.mpr fun i => (normal_slot pm e w i).continuous
  have cg : Continuous G := by
    change Continuous (fun z : Phase => (t-s) * K (z.1-(t-s) • (w:Space)) * A z.2)
    fun_prop
  obtain ⟨B,d⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space) L)).exists_bound_of_continuousOn
    c.continuousOn
  obtain ⟨D,j⟩ := hk.exists_bound_of_continuous ck.continuous
  have bd (z : Phase) (u : z.2.2 ∈ closedBall 0 L) : ‖G z‖ ≤ ‖t-s‖ * D * B := by
    change ‖(t-s) * K (z.1-(t-s) • (w:Space)) * A z.2‖ ≤ _
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (j _) (norm_nonneg _)) (d z.2 ⟨mem_univ _,u⟩)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (j 0)))
  have obs (J : Phase → Phase) (mJ : Measurable J) (r : ∀ z, ‖(J z).2.2‖ = ‖z.2.2‖) :
      Integrable (fun z => g z * G (J z)) ν := by
    apply ((L1.integrable_coeFn g).norm.mul_const (‖t-s‖ * D * B)).mono'
      ((L1.integrable_coeFn g).aestronglyMeasurable.mul
       (cg.measurable.comp mJ).aestronglyMeasurable)
    filter_upwards [off] with z hz
    rw [Pi.mul_apply, Function.comp_apply,norm_mul]
    by_cases p : z.2.2 ∈ closedBall (0:Space) L
    · exact mul_le_mul_of_nonneg_left (bd _ (by simpa only [mem_closedBall_zero_iff,r] using p))
        (norm_nonneg _)
    simp [hz p]
  let Y := multi h δ
  have v := ((integrable_finsetSum Finset.univ fun k _ =>
    obs (Y.phase k) (Y.mp k).measurable (multi_norm h δ k)).div_const 6).sub
      (obs id measurable_id (fun _ => rfl))
  apply (v.div_const δ).congr
  filter_upwards with z
  change ((∑ k, g z * ((t-s) * K (z.1-(t-s) • (w:Space)) *
    normal m b z.2.1 w (turn (angularStep (rate z.2.1 ‖z.2.2‖) δ) k z.2.2)))/6 - g z * G z)/δ = _
  simp only [rotation,AngleTest.operator,G,eval,rayTest,multiplier,← Finset.mul_sum]
  ring


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
