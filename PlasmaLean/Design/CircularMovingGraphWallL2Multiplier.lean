/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Compose

/-! # Uniform control of the three tangential multipliers -/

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


variable {i : CurvedFace} {δ : ℝ}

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

private def multiplier (i : CurvedFace) (k : Fin 3) (z : Plane × Space) :=
  (i.area z.1^2 * i.speed z.1)⁻¹ * cross z.2 (i.N z.1) k

private theorem multiplier_smooth (i : CurvedFace) (k : Fin 3) :
    ContDiff ℝ 1 (multiplier i k) := by
  have pos (q) : 0 < i.area q ^ 2 * i.speed q :=
    mul_pos (pow_pos (jac_positive i.toClockFace q) _) (i.pos.trans_le (i.le q))
  have u : ContDiff ℝ 1 (fun q => (i.area q^2 * i.speed q)⁻¹) :=
      ((i.area_smooth.pow 2).mul i.an.contDiff).inv (fun q => (pos q).ne')
  have d := (crossBilinear.contDiff.comp (contDiff_snd (E := Plane))).clm_apply
      ((show ContDiff ℝ 1 i.N from i.normal_analytic.contDiff).comp contDiff_fst)
  exact (u.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜:=ℝ) k).contDiff.comp d)

private theorem multiplier_zero (i : CurvedFace) (k : Fin 3) (q : Plane) :
    multiplier i k (q,0) = 0 := by
  fin_cases k <;> simp [multiplier,cross,crossProduct]

set_option maxHeartbeats 460000 in
theorem small_tangent (i : CurvedFace) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ X : Map3, ContDiff ℝ 1 X → Small ε X →
      (∀ q, ∃ u, fderiv ℝ i.toTestFace.map q u = X q) →
      (∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) → ∀ q, X (q+t) = X q) →
      SmallTangential i X δ := by
  have pos (q) : 0 < i.area q ^ 2 * i.speed q :=
    mul_pos (pow_pos (jac_positive i.toClockFace q) _) (i.pos.trans_le (i.le q))
  have all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : Fin 3, ∀ η : Map3, ContDiff ℝ 1 η →
      Small ε η → Small δ (fun q => multiplier i k (q,η q)) := eventually_all.mpr (fun k => small_compose (multiplier i k)
    (fun _ => (multiplier_smooth i k).contDiffAt) (multiplier_zero i k) p)
  filter_upwards [all] with ε close X cx small tx px
  let r := fun k : Fin 3 => fun q => multiplier i k (q,X q)
  have c (k) : ContDiff ℝ 1 (r k) := (multiplier_smooth i k).comp (contDiff_id.prodMk cx)
  have per (k) : Periodic (r k) := by
    have a (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π))
        (per : ∀ q, i.toTestFace.map (q+t) = i.toTestFace.map q)
        (q : Plane) : r k (q+t) = r k q := by
      simp only [r,multiplier,CurvedFace.area,jac_per per q,clock_periods i.vel t per q,px t ht q,i.per t per q]
    exact ⟨fun x y => by simpa using a _ (Or.inl rfl) i.emb.periodicTorus.torusMap_add_θ (x,y),
      fun x y => by simpa using a _ (Or.inr rfl) i.emb.periodicTorus.torusMap_add_φ (x,y)⟩
  refine ⟨r,fun k => ⟨c k,per k,fun q hq =>
    ⟨(close k X cx small q hq).1.le,(close k X cx small q hq).2.le⟩⟩,?_⟩
  intro q
  apply triple _ _ _ (i.unit q) _ (pos q)
  obtain ⟨u,e⟩ := tx q
  rw [← e,i.normal]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
