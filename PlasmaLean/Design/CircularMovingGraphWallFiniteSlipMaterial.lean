/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteSlipTrial

/-! # Endpoint formulas for material data on the open regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallPath.Nonlinear

namespace Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)


open Endpoint

variable {η : ℝ} {T Φ : Space ≃ₜ Space} {X Y : Space → Space}

/-- A cell isotopy on the closed unit interval suffices. Reparametrizing
by the range of the cosine removes any continuation hypothesis at its ends. -/
theorem isotopy (P : ℝ → Space ≃ₜ Space) (a : P 0 = Homeomorph.refl _)
    (b : P 1 = T) (c : ContDiffOn ℝ 2 (fun x : ℝ × Space => P x.1 x.2)
      (Icc (0:ℝ) 1 ×ˢ univ)) (h : ∀ t ∈ Icc (0:ℝ) 1, P t '' D = D)
    (j : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) : MaterialPath D T := by
  let r (t : ℝ) := (1 - cos (π * t)) / 2
  have k (t) : r t ∈ Icc (0:ℝ) 1 := by
    unfold r
    exact ⟨by linarith [cos_le_one (π*t)],by linarith [neg_one_le_cos (π*t)]⟩
  have z : r 0 = 0 := by simp [r]
  have e : r 1 = 1 := by norm_num [r]
  have cr : ContDiff ℝ 2 r := (contDiff_const.sub
    (contDiff_const.mul contDiff_id).cos).div_const _
  exact ⟨P ∘ r,by simp [z,a],by simp [e,b],
    c.comp_contDiff ((cr.comp contDiff_fst).prodMk contDiff_snd)
      (fun x => ⟨k x.1,mem_univ _⟩),fun t _ => h _ (k t),j⟩

theorem endpoint (a : Candidate D η T) :
    ContDiff ℝ 1 T ∧ T '' D = D ∧ ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det :=
  a.elim MaterialPath.endpoint fun s => ⟨s.regular,s.keep,s.positive⟩

/-- Orientation removes the absolute determinant in the Piola push. -/
theorem data (a : Candidate D η T) (X : Space → Space) {x : Space} (h : x ∈ D) :
    density T (T x) = (fderiv ℝ T x).det⁻¹ ∧
    (X + (pushField T X - X)) (T x) =
      (fderiv ℝ T x).det⁻¹ • fderiv ℝ T x (X x) := by
  rw [add_sub_cancel]
  simp [density,pushField,abs_of_pos ((endpoint a).2.2 _ (subset_closure h))]

/-- The two-stage push agrees with the material law for the composite map
at every point of the original cell. -/
theorem compose (a : Candidate D η T) (X : Space → Space) (c : ContDiff ℝ 1 Φ)
    (j : ∀ x, 0 < (fderiv ℝ Φ x).det) {x : Space} (h : x ∈ D) :
    let L := T.trans Φ
    density T (T x) / (fderiv ℝ Φ (T x)).det = (fderiv ℝ L x).det⁻¹ ∧
    pushField Φ (X + (pushField T X - X)) (L x) =
      (fderiv ℝ L x).det⁻¹ • fderiv ℝ L x (X x) := by
  have z := (endpoint a).1
  have p : 0 < (fderiv ℝ (T.trans Φ) x).det := by
    rw [Euler.det_comp z c]
    exact mul_pos (j _) ((endpoint a).2.2 _ (subset_closure h))
  dsimp only
  rw [add_sub_cancel,← Euler.push_comp z c,← Euler.density_comp z c]
  change density (T.trans Φ) ((T.trans Φ) x) = _ ∧ _
  simp [density,pushField,abs_of_pos p]

end Slip
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
