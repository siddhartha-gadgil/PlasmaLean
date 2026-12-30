/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Frame
public import PlasmaLean.Design.CircularMovingGraphAuditWork

/-! # C¹ tangential density bounds on a reference face -/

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

variable {i o : CurvedFace} {X Y U V : Map3} {A B : Plane → Plane}
    {D : Set Space} {f g : Label} {E : ℝ}

private theorem triple (W N : Space) (a : ℝ) (u : ‖N‖ = 1) (o : ⟪W,N⟫ = 0) (p : 0 < a) :
    W = a • ((a⁻¹ * cross W N 0) • cross N (coordVec 0) +
      (a⁻¹ * cross W N 1) • cross N (coordVec 1) +
      (a⁻¹ * cross W N 2) • cross N (coordVec 2)) := by
  have e : cross W N 0 • cross N (coordVec 0) +
      cross W N 1 • cross N (coordVec 1) + cross W N 2 • cross N (coordVec 2) =
      ⟪N,N⟫ • W - ⟪W,N⟫ • N := by
    rw [PiLp.inner_apply N N]
    ext k
    fin_cases k <;> simp [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring
  simp only [smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  rw [e,o,real_inner_self_eq_norm_sq,u,one_pow,one_smul,zero_smul,sub_zero]

private theorem bound_labels (r : Fin 3 → Label) (c : ∀ k, ContDiff ℝ 1 (r k))
    (p : ∀ k, Periodic (r k)) :
    ∃ M : ℝ, ∀ k, WallL2.SmallLabel (r k) M := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  choose C b using fun k => cp.exists_bound_of_continuousOn
    ((c k).continuous.norm.add ((c k).continuous_fderiv one_ne_zero).norm).continuousOn
  refine ⟨∑ k, |C k|,fun k => ⟨c k,p k,?_⟩⟩
  intro q hq
  have e : ‖r k q‖ + ‖fderiv ℝ (r k) q‖ ≤ ∑ j, |C j| :=
    (le_abs_self _).trans ((b k q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k))))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans e,
    (le_add_of_nonneg_left (norm_nonneg _)).trans e⟩

theorem tangent (cx : ContDiff ℝ 1 X)
    (tx : ∀ q, ∃ u, fderiv ℝ i.toTestFace.map q u = X q)
    (px : ∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) → ∀ q, X (q+t) = X q) :
    ∃ M : ℝ, WallL2.SmallTangential i X M := by
  let r := fun k : Fin 3 => fun q => (i.area q^2 * i.speed q)⁻¹ * cross (X q) (i.N q) k
  have pos (q) : 0 < i.area q ^ 2 * i.speed q :=
    mul_pos (pow_pos (jac_positive i.toClockFace q) _) (i.pos.trans_le (i.le q))
  have c (k) : ContDiff ℝ 1 (r k) := by
    have u : ContDiff ℝ 1 (fun q => (i.area q^2 * i.speed q)⁻¹) :=
      ((i.area_smooth.pow 2).mul i.an.contDiff).inv (fun q => (pos q).ne')
    have d := (crossBilinear.contDiff.comp cx).clm_apply
      (show ContDiff ℝ 1 i.N from i.normal_analytic.contDiff)
    exact u.mul ((EuclideanSpace.proj (𝕜:=ℝ) k).contDiff.comp d)
  have p (k) : Periodic (r k) := by
    have a (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π))
        (per : ∀ q, i.toTestFace.map (q+t) = i.toTestFace.map q)
        (q : Plane) : r k (q+t) = r k q := by
      simp only [r,CurvedFace.area,jac_per per q,clock_periods i.vel t per q,px t ht q,i.per t per q]
    exact ⟨fun x y => by simpa using a _ (Or.inl rfl) i.emb.periodicTorus.torusMap_add_θ (x,y),
      fun x y => by simpa using a _ (Or.inr rfl) i.emb.periodicTorus.torusMap_add_φ (x,y)⟩
  obtain ⟨M,b⟩ := bound_labels r c p
  refine ⟨M,r,b,?_⟩
  intro q
  apply triple _ _ _ (i.unit q) _ (pos q)
  obtain ⟨u,e⟩ := tx q
  rw [← e,i.normal]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
