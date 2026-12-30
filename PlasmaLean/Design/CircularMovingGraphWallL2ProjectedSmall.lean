/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2TraceProjection

/-! # Continuity of tangential projection in the first derivative norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B K N : Map3} {δ ε l m n : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

private def unitJet (i : CurvedFace) (z : Plane × Shift) : Space :=
  let D := ContinuousLinearMap.id ℝ Space + z.2.1
  let N := D.inverse.adjoint (i.N z.1)
  ‖N‖⁻¹ • N

private theorem unitJet_base (i : CurvedFace) (q : Plane) : unitJet i (q,0) = i.N q := by
  simp [unitJet,i.unit]

private theorem unitJet_smooth (i : CurvedFace) (q : Plane) :
    ContDiffAt ℝ 1 (unitJet i) (q,0) := by
  let D (z : Plane × Shift) := ContinuousLinearMap.id ℝ Space + z.2.1
  have d : ContDiff ℝ 1 D := contDiff_const.add contDiff_snd.fst
  have inv : (D (q,0)).IsInvertible := by
    simp only [D,Prod.fst_zero,add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have c := (inv.contDiffAt_map_inverse (n := 1)).comp (q,0) d.contDiffAt
  let N (z : Plane × Shift) := (D z).inverse.adjoint (i.N z.1)
  have ne : N (q,0) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [N,D,i.unit]
  have adj : ContDiff ℝ 1 (fun L : Space →L[ℝ] Space => L.adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).contDiff
  have s : ContDiffAt ℝ 1 N (q,0) :=
    (adj.contDiffAt.comp _ c).clm_apply
      (i.normal_analytic.contDiff.comp contDiff_fst).contDiffAt
  exact ((s.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul s

private def projectedError (i : CurvedFace) (A : Map3) (z : Plane × Shift) : Space :=
  z.2.2 - ⟪A z.1 + z.2.2,unitJet i z⟫ • unitJet i z

private theorem error_smooth (i : CurvedFace) (a : ContDiff ℝ 1 A) (q : Plane) :
    ContDiffAt ℝ 1 (projectedError i A) (q,0) := by
  have h := unitJet_smooth i q
  have g : ContDiff ℝ 1 (fun z : Plane × Shift => A z.1 + z.2.2) :=
    (a.comp contDiff_fst).add contDiff_snd.snd
  exact contDiffAt_snd.snd.sub ((g.contDiffAt.inner ℝ h).smul h)

private theorem error_zero (i : CurvedFace)
    (t : ∀ q, ⟪A q,i.N q⟫ = 0) (q : Plane) : projectedError i A (q,0) = 0 := by
  simp [projectedError,unitJet_base,t]

theorem small_projected (i : CurvedFace) (a : ContDiff ℝ 1 A)
    (t : ∀ q, ⟪A q,i.N q⟫ = 0) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (X : Space → Space),
      Move Ψ W ε → ContDiff ℝ 1 (X ∘ movedPoint Ψ i) →
      Small ε (X ∘ movedPoint Ψ i - A) →
      Small δ (projected i Ψ X ∘ movedPoint Ψ i - A) := by
  obtain ⟨b,u,pb⟩ := ((small_compose _ (error_smooth i a) (error_zero i t) p).and
    self_mem_nhdsWithin).exists
  filter_upwards [change_small i pb,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pb)]
    with ε s pe Ψ W X m cx k
  have d := change_smooth i m.smooth
  have h := u _ (d.prodMk (cx.sub a)) ((s Ψ W m).pair (k.mono (le_of_lt pe)) d (cx.sub a))
  have eq (q : Plane) :
      projectedError i A (q,strain i Ψ q,(X ∘ movedPoint Ψ i - A) q) =
      (projected i Ψ X ∘ movedPoint Ψ i - A) q := by
    simp only [projectedError,unitJet,strain,Pi.sub_apply,Function.comp_apply,
      add_sub_cancel,projected_apply,movedNormal,conormal]
    rw [sub_right_comm]
  exact (funext eq) ▸ h

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
