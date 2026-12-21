/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularObservable

/-! # Euclidean displacement of the circular trajectory family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter
open scoped Topology

/-- Physical offset for a radial and vertical displacement. -/
def offset (z : Plane) (t : ℝ) : Euclid3 := z.1 • circle t + z.2 • coordVec 2

/-- Position is affine in the transverse displacement. -/
theorem position_offset (z : Plane) (t : ℝ) :
    position t z.1 z.2 = circle t + offset z t := by
  simp [position, offset, add_smul, add_assoc]

private theorem norm_offset (z : Plane) (t : ℝ) :
    ‖offset z t‖ ≤ 2 * ‖z‖ := by
  have hu : ‖circle t‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,circle,coordVec,cos_sq_add_sin_sq]
  have hv : ‖coordVec 2‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [coordVec]
  have hc : ‖circle t‖ = 1 := by nlinarith [norm_nonneg (circle t)]
  have hz : ‖coordVec 2‖ = 1 := by nlinarith [norm_nonneg (coordVec 2)]
  unfold offset
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,hc,hz,mul_one,mul_one,two_mul,Prod.norm_def]
  exact add_le_add (le_max_left ..) (le_max_right ..)

/-- The rescaled physical offset converges uniformly for all angles
of the prescribed compact arc. -/
theorem offset_limit {p : Poly} {T : ℝ} (g : Flow p T) (x y : ℝ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖e⁻¹ • offset (g.ray x y e t) t - offset (displacement x y t) t‖ < δ := by
  filter_upwards [(g.estimate x y (δ/4) (by positivity)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e h he t ht
  have hn : e ≠ 0 := he
  have hh : ‖e⁻¹ • (g.ray x y e t - e • displacement x y t)‖ ≤ δ/4 := by
    rw [norm_smul,norm_inv]
    apply le_trans (mul_le_mul_of_nonneg_left (h t ht) (by positivity))
    rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),mul_one]
  have eq : e⁻¹ • offset (g.ray x y e t) t - offset (displacement x y t) t =
      offset (e⁻¹ • (g.ray x y e t - e • displacement x y t)) t := by
    rw [smul_sub,inv_smul_smul₀ hn]
    simp only [offset,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_add,smul_smul,smul_eq_mul,sub_smul]
    abel
  rw [eq]
  exact (norm_offset ..).trans_lt (by linarith)

/-- The physical linearized displacement depends continuously on angle. -/
theorem offset_cont {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (x y : ℝ) :
    Continuous (fun t => offset (displacement x y t) t) := by
  have cr : Continuous (displacement x y) := continuous_iff_continuousAt.mpr
    (fun t => (linearized hh hp x y t).continuousAt)
  have cc : Continuous circle := continuous_iff_continuousAt.mpr
    (fun t => (circle_deriv t).continuousAt)
  exact (cr.fst.smul cc).add (cr.snd.smul continuous_const)

end PlasmaLean.Circular.Construction.Flow
