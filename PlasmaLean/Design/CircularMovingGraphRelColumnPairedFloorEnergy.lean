/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedFloor
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedKernel

/-! # Electric contribution from the varying entropy floor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open Flight Flight.Species Rel.Kernel

def floorFlux (η : ℝ) (W : Y × Y → ℝ) (R U : Y → ℝ) (E : ℝ → Space) (x : Y × Y) :=
  ∑ j, (pairedRotation j W x * m (R x.1) (increment η U x) +
    W x * dm (R x.1) (increment η U x) * pairedRotation j (increment η U) x) *
    (⟪E x.1.1,axisVelocity j x.1.2⟫ / R x.1^3)

variable {W : Y × Y → ℝ} {R U : Y → ℝ} {E : ℝ → Space} {B : ℝ}

theorem electric_floor (η : ℝ) (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (r : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (q : SpinFree R) (u : ContDiff ℝ ∞ U)
    (e : Measurable E) (b : ∀ z, ‖E z‖ ≤ B) :
    let G := fun x => W x * m (R x.1) (increment η U x) * (⟪E x.1.1,x.1.2⟫ / R x.1^3)
    Integrable G ∧ Integrable (floorFlux η W R U E) ∧
      (∫ x, G x) = 1/2 * ∫ x, floorFlux η W R U E x := by
  intro G
  let A := fun x => (R x ^ 3)⁻¹
  let D := fun x : Y × Y => m (R x.1) (increment η U x)
  let F := fun x : Y × Y => A x.1 * (W x * D x)
  have ca : ContDiff ℝ ∞ A := (r.pow 3).inv (fun x => pow_ne_zero _ (p x).ne')
  have ar : SpinFree A := fun z v w l => by simp only [A,q z v w l]
  have d := increment_smooth η u
  have cd : ContDiff ℝ ∞ D := paired_radial_smooth r d p m_smooth
  have cf : ContDiff ℝ ∞ F := (ca.comp contDiff_fst).mul (c.mul cd)
  have kf : HasCompactSupport F := (show HasCompactSupport (fun x => W x * D x) from k.mul_right).mul_left
  have g : G = fun x => F x * ⟪x.1.2,E x.1.1⟫ := by
    funext x
    simp only [G,F,D,A,real_inner_comm x.1.2]
    ring
  have h : floorFlux η W R U E =
      fun x => ∑ i, pairedRotation i F x * ⟪axisVelocity i x.1.2,E x.1.1⟫ := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    have j : pairedRotation i D x = dm (R x.1) (increment η U x) *
        pairedRotation i (increment η U) x :=
      paired_radial i r q (d.differentiable (by simp)) x (m_smooth (p _) _) (m_d (p _) _)
    unfold F
    rw [(ar.fst ca).pass (c.mul cd)]
    dsimp only
    rw [paired_mul i (c.differentiable (by simp))
      (cd.differentiable (by simp)),j,real_inner_comm]
    unfold A D
    ring
  rw [g,h]
  exact frozen_floor cf kf e b


def radius (b : ℝ) (x : Y) := softRadius b x.2

variable {b : ℝ}

theorem radius_pos (b : ℝ) (x : Y) : 0 < radius b x := by
  apply Real.sqrt_pos.mpr
  by_cases h : x.2 = 0
  · simp [h]
  exact add_pos_of_pos_of_nonneg (by positivity) (smoothTransition.nonneg _)

theorem radius_smooth (b : ℝ) : ContDiff ℝ ∞ (radius b) := by
  have d : ContDiff ℝ ∞ (fun x : Y => ‖x.2‖^2) := contDiff_snd.norm_sq ℝ
  exact (d.add ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).comp
      (contDiff_const.sub (d.div_const _)))).sqrt (fun x => (Real.sqrt_pos.mp (radius_pos b x)).ne')

theorem radius_radial (b : ℝ) : SpinFree (radius b) :=
  fun z p q h => by simp only [radius,softRadius,h]

theorem radius_eq (pb : 0 < b) {x : Y} (l : b ≤ ‖x.2‖) : radius b x = ‖x.2‖ := by
  have s : 1 - ‖x.2‖^2/b^2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < b^2)).mpr
      (by simpa using pow_le_pow_left₀ pb.le l 2))
  rw [radius,softRadius,smoothTransition.zero_of_nonpos s,add_zero,sqrt_sq (norm_nonneg _)]

theorem radius_force (pb : 0 < b) {x : Y} (l : b < ‖x.2‖)
    (e : ℝ) (E H : ℝ → Space) (i : Fin 6) :
    fderiv ℝ (radius b) x (velocityField e E H i x) =
      charges e i * ⟪E x.1,x.2⟫ / radius b x := by
  have t := pb.trans l
  have h := (hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).norm_sq.sqrt (by positivity)
  have u : radius b =ᶠ[𝓝 x] (fun y : Y => √(‖y.2‖^2)) := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds l)] with y hy
    exact (radius_eq pb (le_of_lt hy)).trans (sqrt_sq (norm_nonneg _)).symm
  rw [(h.congr_of_eventuallyEq u).fderiv,radius_eq pb l.le]
  have j : ⟪x.2,cross (Average.V (masses i) x.2) (H x.1)⟫ = 0 := by
    unfold Average.V
    change ⟪x.2,crossBilinear.flip (H x.1) (_ • x.2)⟫ = 0
    rw [map_smul,real_inner_smul_right]
    exact mul_eq_zero_of_right _ (inner_cross_left_self _ _)
  simp [velocityField,force,sqrt_sq (norm_nonneg _),real_inner_smul_right,inner_add_right,j,
    real_inner_comm (E x.1) x.2]
  ring

/-- The signed correction in pairedSpace equals the angular flux with
coefficient minus half the species charge. -/
theorem radius_floor (η : ℝ) (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (pb : 0 < b) (low : ∀ x, W x ≠ 0 → 2*b ≤ ‖x.1.2‖)
    (u : ContDiff ℝ ∞ U) (e : ℝ) (H : ℝ → Space) (i : Fin 6)
    (me : Measurable E) (bd : ∀ z, ‖E z‖ ≤ B) :
    let R := radius b
    let G := fun x => W x * (m (R x.1) (increment η U x) / R x.1^2) *
      fderiv ℝ R x.1 (velocityField e E H i x.1)
    Integrable G ∧ Integrable (floorFlux η W R U E) ∧
      -(∫ x, G x) = -(charges e i / 2) * ∫ x, floorFlux η W R U E x := by
  intro R G
  obtain ⟨a,j,s⟩ := electric_floor η c k (radius_smooth b) (radius_pos b)
    (radius_radial b) u me bd
  have h : G = fun x => charges e i *
      (W x * m (R x.1) (increment η U x) * (⟪E x.1.1,x.1.2⟫ / R x.1^3)) := by
    funext x
    by_cases l : W x = 0
    · simp [G,l]
    unfold G R
    rw [radius_force pb (show b < ‖x.1.2‖ by linarith [low x l])]
    ring
  rw [h,integral_const_mul]
  refine ⟨a.const_mul _,j,?_⟩
  unfold R
  rw [s]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
