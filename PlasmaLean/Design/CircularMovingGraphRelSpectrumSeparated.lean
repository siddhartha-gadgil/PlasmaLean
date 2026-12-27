/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumLaw

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Average (Spacetime drift jumps)

def spacetime : ℝ × Point →L[ℝ] Spacetime :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ Point).prod
      ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)))

def separated (i : Fin 6) (b : Spacetime → ℝ) (ψ : Space → ℝ) : Weight :=
  fun j => if j = i then (b ∘ spacetime) * (ψ ∘ pp) else 0

variable {b : Spacetime → ℝ} {ψ : Space → ℝ}

theorem separated_smooth (i : Fin 6) (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ) (j) :
    ContDiff ℝ 1 (separated i b ψ j) := by
  unfold separated
  split
  · exact (c.comp spacetime.contDiff).mul (d.comp pp.contDiff)
  exact contDiff_const

theorem separated_compact (i : Fin 6) (c : HasCompactSupport b) (d : HasCompactSupport ψ) (j) :
    HasCompactSupport (separated i b ψ j) := by
  let S := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph
  let F := (ContinuousLinearEquiv.prodAssoc ℝ ℝ Space Space).toHomeomorph
  let A := b ∘ S.symm
  have s : HasCompactSupport A := c.comp_homeomorph _
  have g : HasCompactSupport (fun z : (ℝ × Space) × Space => A z.1 * ψ z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (s.isCompact.prod d.isCompact)
    intro z hz
    exact ⟨subset_closure (left_ne_zero_of_mul hz),
      subset_closure (right_ne_zero_of_mul hz)⟩
  unfold separated
  split
  · exact g.comp_homeomorph F.symm
  exact HasCompactSupport.zero

theorem separated_stream (i : Fin 6) (m q : Fin 6 → ℝ) (D B : Flight.Field)
    (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ) (j) (z : ℝ × Point) :
    stream m q D B (separated i b ψ) j z =
      if j = i then b (spacetime z) * fderiv ℝ ψ z.2.2 (Flight.force (m i) (q i) D B z.1 z.2).2 +
        ψ z.2.2 * fderiv ℝ b (spacetime z) (Average.drift (m i) z.2.2) else 0 := by
  unfold stream separated
  split
  · subst j
    have l := ((c.differentiable one_ne_zero _).hasFDerivAt.comp z spacetime.hasFDerivAt).mul
      ((d.differentiable one_ne_zero _).hasFDerivAt.comp z pp.hasFDerivAt)
    rw [l.fderiv]
    rfl
  simp

theorem separated_rotate (i : Fin 6) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (j) (z : ℝ × Point) :
    rotated rate δ (separated i b ψ) j z =
      if j = i then b (spacetime z) * jumps (rate i) δ ψ z.2.2 else 0 := by
  by_cases e : j = i
  · subst j
    simp only [rotated,jumps,separated,ite_true,Pi.mul_apply,Function.comp_apply]
    change ((∑ k, b (spacetime z) * ψ (turn (angularStep (rate i ‖z.2.2‖) δ) k z.2.2))/6 -
      b (spacetime z) * ψ z.2.2)/δ = _
    rw [← Finset.mul_sum]
    ring
  simp [rotated,jumps,separated,e]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
