/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipRate

/-! # The material energy correction for physical conserving paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

variable {V B : Space → Space} {D Ω : Set Space} {γ s : ℝ}
    {A : ℝ → Space → Space} {n : ℝ → Space → ℝ}

/-- Material energy using the actual magnetic field A and relative mass n
on the common starting region. Both are evaluated before deforming that region. -/
def relativeMaterial (V A : Space → Space) (n : Space → ℝ) (p γ r : ℝ) (x : Space) :=
  ‖A x + r • fderiv ℝ V x (A x)‖ ^ 2 / pathJac V r x +
    2 * p * (pathJac V r x) ^ (1 - γ) * (n x) ^ γ / (γ - 1)

/-- Recover the uncorrected energy when the relative mass stays one. -/
theorem relativeMaterial_one (V B : Space → Space) (p γ r : ℝ) :
    relativeMaterial V B 1 p γ r = material V B p γ r := by
  funext x
  simp [relativeMaterial, material]

/-- Reconstruction from the extended difference quotients is exact for all r. -/
theorem relativeMaterial_eq (V : Space → Space) (p γ r : ℝ)
    (ea : EqOn (A 0) B D) (en : EqOn (n 0) (fun _ => 1) D) :
    EqOn (relativeMaterial V (A r) (n r) p γ r)
      (slipMaterial V B (slipRate A r) (slipRate n r) p γ r) D := by
  intro x hx
  have eb := slipRate_eq A r x
  have em := slipRate_eq n r x
  rw [ea hx] at eb
  rw [en hx, smul_eq_mul] at em
  simp only [relativeMaterial, slipMaterial, eb, em]

/-- Conservation along an actual path implies all three rate constraints.
The full path need only be differentiable in the uniform norm at zero. -/
theorem slip_path_moments (cv : ContDiff ℝ 2 V)
    (cp : IsCompact (closure D)) (md : MeasurableSet D) (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (ps : 0 < s) (cu : ContinuousOn (Function.uncurry (slipRate A)) (closedBall 0 s ×ˢ closure D))
    (ch : ContinuousOn (Function.uncurry (slipRate n)) (closedBall 0 s ×ˢ closure D))
    (ea : EqOn (A 0) B D) (en : EqOn (n 0) (fun _ => 1) D)
    (ub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x, A r x⟫) = (∫ x in D, ⟪B x, B x⟫))
    (mass : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, n r x) = (∫ _ in D, (1 : ℝ)))
    (ug : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      (∫ x in D, ⟪gradient (fun y => ⟪B y, V y⟫) x, A r x⟫) =
      (∫ x in D, ⟪gradient (fun y => ⟪B y, V y⟫) x, B x⟫)) :
    (∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x, slipRate A r x⟫) = 0) ∧
    (∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, slipRate n r x) = 0) ∧
    (∫ x in D, ⟪slipRate A 0 x, gradient (fun y => ⟪B y, V y⟫) x⟫) = 0 := by
  have cv1 : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have c : ContDiffOn ℝ 1 (fun y => ⟪B y, V y⟫) Ω := cb.inner ℝ cv1.contDiffOn
  have cg : ContinuousOn (gradient (fun y => ⟪B y, V y⟫)) (closure D) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
      ((c.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
  have b := cb.continuousOn.mono sub
  have m : ∀ r, ∀ x ∈ D, n r x = 1 + r * slipRate n r x := by
    intro r x hx
    simpa only [en hx, smul_eq_mul] using (slipRate_eq n r x).symm
  exact ⟨(slip_field_moment cp md ps b b cu ea ub).1,
    (slip_scalar_moment cp md ps continuousOn_const ch m mass).1,
    (slip_field_moment cp md ps b cg cu ea ug).2⟩

/-- On the compact closed cell take continuous representatives of the
physical paths, differentiable at zero in the uniform norm. The normalized
energy increment depends only on their initial derivatives. Conservation
is imposed directly on the paths and no second derivatives are used. -/
theorem slip_path_limit [CompactSpace ↥(closure D)] (cv : ContDiff ℝ 2 V)
    (md : MeasurableSet D) (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    {a : ℝ → C(↥(closure D), Space)} {m : ℝ → C(↥(closure D), ℝ)}
    (ps : 0 < s) (ca : ContinuousOn a (closedBall 0 s)) (cm : ContinuousOn m (closedBall 0 s))
    (da : DifferentiableAt ℝ a 0) (dm : DifferentiableAt ℝ m 0)
    (ra : ∀ t ∈ closedBall 0 s, ∀ x : closure D, A t x = a t x)
    (rn : ∀ t ∈ closedBall 0 s, ∀ x : closure D, n t x = m t x)
    (ea : EqOn (A 0) B D) (en : EqOn (n 0) (fun _ => 1) D) (p : ℝ) (hg : 1 < γ)
    (ub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x, A r x⟫) = (∫ x in D, ⟪B x, B x⟫))
    (mass : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, n r x) = (∫ _ in D, (1 : ℝ)))
    (ug : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      (∫ x in D, ⟪gradient (fun y => ⟪B y, V y⟫) x, A r x⟫) =
      (∫ x in D, ⟪gradient (fun y => ⟪B y, V y⟫) x, B x⟫)) :
    let U := fun x => deriv (fun t => A t x) 0
    let h := fun x => deriv (fun t => n t x) 0
    Tendsto (fun r => ((∫ x in D, relativeMaterial V (A r) (n r) p γ r x) -
      (∫ x in D, material V B p γ r x)) / r ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ x in D, ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) +
        γ * p * (∫ x in D, h x ^ 2 - 2 * h x * fieldDiv V x))) := by
  have cp : IsCompact (closure D) := isCompact_iff_compactSpace.mpr inferInstance
  have cu := slipRate_cont (closedBall_mem_nhds (0 : ℝ) ps) ca da ra
  have ch := slipRate_cont (closedBall_mem_nhds (0 : ℝ) ps) cm dm rn
  obtain ⟨b, z, g⟩ := slip_path_moments cv cp md op sub cb ps cu ch ea en ub mass ug
  have lim := slip_limit cv cp md op sub cb curl div ps cu ch p hg b z g
  simp_rw [slipRate_zero] at lim
  refine lim.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [setIntegral_congr_fun md (relativeMaterial_eq V p γ r ea en)]

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
