/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedProbe
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereShift

/-! # Cancellation of the backward wave operator by spherical integration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

abbrev Covector := Space →L[ℝ] ℝ
abbrev Tensor := Space →L[ℝ] Covector

def along (k : Space → ℝ) (a x : Space) := fderiv ℝ k x a

def tangentPart (e w : Space) := e - ⟪e,w⟫ • w

theorem tangent_smooth (e : Space) : ContDiff ℝ 1 (tangentPart e) := by
  unfold tangentPart
  exact contDiff_const.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)

theorem tangential (e : Space) (w : Ray) : ⟪tangentPart e w,(w:Space)⟫ = 0 := by
  rw [tangentPart,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp w.property]
  ring

theorem spin_orthogonal (i : Fin 3) (x : Space) : ⟪x,spin i x⟫ = 0 := by
  fin_cases i <;> simp [spin,crossBilinear_apply,cross,cross_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three] <;> ring

theorem tangent_kappa (e : Space) (w : Ray) : kappa (tangentPart e) w = 2 * ⟪e,(w:Space)⟫ := by
  have h := spin_sum (f:=fun _ => 1) w contDiffAt_const
    (tangent_smooth e).contDiffAt (tangential e w)
  have l (i : Fin 3) :
      spinTest (fun _ => 1) (tangentPart e) i = fun x => ⟪e,spin i x⟫ := by
    ext x
    simp [spinTest,tangentPart,inner_sub_left,real_inner_smul_left,spin_orthogonal]
  have d (i : Fin 3) (x : Space) :
      fderiv ℝ (fun z => ⟪e,spin i z⟫) x (spin i x) = ⟪e,spin i (spin i x)⟫ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const e) (spin i).differentiableAt]
    simp
  simp_rw [l,d] at h
  rw [← inner_sum,spin_total,real_inner_smul_right] at h
  simp at h
  linarith

theorem expand (w : Space) : ∑ i, ⟪coord i,w⟫ • coord i = w := by
  ext j
  simp [coord,Pi.single_apply]

theorem along_smooth {k : Space → ℝ} (h : ContDiff ℝ ∞ k) (v : Space) :
    ContDiff ℝ ∞ (along k v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- Pointwise in the source point and time. No value of a measurable
field on an individual sphere is used. -/
def waveError (k : Space → ℝ) (y : Space) (r : ℝ) (w : Ray) :=
  2 * fderiv ℝ k (y-r • (w:Space)) (w:Space) +
    r * ((∑ i, fderiv ℝ (along k (coord i)) (y-r • (w:Space)) (coord i)) -
      fderiv ℝ (along k (w:Space)) (y-r • (w:Space)) (w:Space))

theorem second (k : Space → ℝ) (h : ContDiff ℝ ∞ k) (v x d : Space) :
    fderiv ℝ (along k v) x d = fderiv ℝ (fderiv ℝ k) x d v := by
  have m : ContDiff ℝ ∞ (fderiv ℝ k) := h.fderiv_right (by simp)
  unfold along
  erw [((m.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).fderiv]
  simp

theorem expand_apply (l : Covector) (w : Space) :
    ∑ i, ⟪coord i,w⟫ * l (coord i) = l w := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg l (expand w)

theorem wave_sum (k : Space → ℝ) (h : ContDiff ℝ ∞ k) (y : Space) (r : ℝ) (w : Ray) :
    waveError k y r w = ∑ i, (along k (coord i) (y-r • (w:Space)) *
      kappa (tangentPart (coord i)) w + r * fderiv ℝ (along k (coord i))
        (y-r • (w:Space)) (tangentPart (coord i) w)) := by
  have a (i) (x : Space) : along k (coord i) x * kappa (tangentPart (coord i)) w =
      2 * (⟪coord i,(w:Space)⟫ * fderiv ℝ k x (coord i)) := by
    rw [tangent_kappa,along]
    ring
  unfold waveError
  simp_rw [a,Finset.sum_add_distrib,← Finset.mul_sum,expand_apply]
  simp only [tangentPart,map_sub,map_smul,smul_eq_mul,Finset.sum_sub_distrib]
  simp only [second k h,expand_apply]

theorem wave_cancel {k : Space → ℝ} (h : ContDiff ℝ ∞ k) (y : Space) (r : ℝ) :
    (∫ w : Ray, waveError k y r w ∂sphereLaw) = 0 := by
  have v (i : Fin 3) : ContDiff ℝ 1 (along k (coord i)) :=
    (along_smooth h _).of_le (by simp)
  have j : Continuous (fun w : Ray => y - r • (w:Space)) :=
    continuous_const.sub ((show Continuous (fun _ : Ray => r) from continuous_const).smul continuous_subtypeVal)
  have l (i) := ray_int (((v i).continuous.comp j).mul
    (kappa_continuous (d:=tangentPart (coord i)) fun _ => (tangent_smooth _).contDiffAt))
  have b (i) := ray_int ((show Continuous (fun _ : Ray => r) from continuous_const).mul
    ((((v i).continuous_fderiv one_ne_zero).comp j).clm_apply
      ((tangent_smooth (coord i)).continuous.comp continuous_subtypeVal)))
  simp_rw [wave_sum k h]
  erw [integral_finsetSum Finset.univ (fun i _ => (l i).add (b i))]
  apply Finset.sum_eq_zero
  intro i _
  erw [integral_add (l i) (b i)]
  have e := sphere_shifted_parts _ (v i) (fun _ => (tangent_smooth (coord i)).contDiffAt)
    (tangential _) y r
  exact add_eq_zero_iff_eq_neg.mpr (by simpa only [neg_neg,Pi.mul_apply,Function.comp_apply] using congrArg Neg.neg e.symm)

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
