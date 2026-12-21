/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularObservable

/-! # Effect of an independent transverse field perturbation at the axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Harmonic Axis
open scoped RealInnerProductSpace

variable {p : Poly}
private abbrev W := ℝ × Plane × Euclid3

/-- Angular field-line equation with an additive Cartesian field correction. -/
def pushedSpeed (p : Poly) (w : ℝ × Plane × Euclid3) :=
  let t := w.1
  let z := w.2.1
  let B := field p (t,z) + w.2.2
  ((1+z.1)*radial t B / angular t B, (1+z.1)*B 2 / angular t B)

/-- Strength after the correction. -/
def pushedMag (p : Poly) (w : ℝ × Plane × Euclid3) := ‖field p (w.1,w.2.1)+w.2.2‖

/-- Arclength density after the correction. -/
def pushedArc (p : Poly) (w : ℝ × Plane × Euclid3) :=
  ‖(1+w.2.1.1) • tangent w.1 + (pushedSpeed p w).1 • circle w.1 +
    (pushedSpeed p w).2 • coordVec 2‖

private theorem mag_axis (hp : Seed.Fits p) (t : ℝ) :
    field p (t,0) = (2-cos t) • tangent t := by
  simp [field,position,axis_field hp]

private theorem speed_axis (hp : Seed.Fits p) (t : ℝ) :
    pushedSpeed p (t,0) = 0 := by
  simpa [pushedSpeed,field,velocity] using velocity_zero hp t

private theorem reg (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 1 (pushedSpeed p) (t,0) ∧ ContDiffAt ℝ 1 (pushedMag p) (t,0) ∧
    ContDiffAt ℝ 1 (pushedArc p) (t,0) := by
  let F := fun w : W => field p (w.1,w.2.1)+w.2.2
  have hF : ContDiffAt ℝ 1 F (t,0) :=
    ((field_smooth hh t).comp (f := fun w : W => (w.1,w.2.1)) (t,0)
      (by fun_prop)).add (by fun_prop)
  have h (i : Fin 3) := (contDiffAt_piLp 2).mp hF i
  have hc : ContDiffAt ℝ 1 (fun w : W => cos w.1) (t,0) := by fun_prop
  have hs : ContDiffAt ℝ 1 (fun w : W => sin w.1) (t,0) := by fun_prop
  have hr := (hc.mul (h 0)).add (hs.mul (h 1))
  have he := (hs.neg.mul (h 0)).add (hc.mul (h 1))
  have hx : ContDiffAt ℝ 1 (fun w : W => 1+w.2.1.1) (t,0) := by fun_prop
  have hn : angular t (F (t,0)) ≠ 0 := by
    have hA : angular t (F (t,0)) = 2-cos t := by
      simp [F,mag_axis hp,angular,tangent,coordVec]
      linear_combination (2-cos t)*sin_sq_add_cos_sq t
    rw [hA]
    linarith [cos_le_one t]
  have hv : ContDiffAt ℝ 1 (pushedSpeed p) (t,0) :=
    ((hx.mul hr).div he hn).prodMk ((hx.mul (h 2)).div he hn)
  refine ⟨hv,hF.norm ℝ ?_,?_⟩
  · intro hz
    apply hn
    rw [hz]
    simp [angular]
  · apply ContDiffAt.norm ℝ
    · exact (ContDiffAt.add (hx.smul (by unfold tangent; fun_prop))
        (hv.fst.smul (by unfold circle; fun_prop))).add (hv.snd.smul contDiffAt_const)
    · simp [speed_axis hp]
      intro hz
      have ht : ‖tangent t‖^2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
      simp [hz] at ht

private def line (t : ℝ) (B : Euclid3) (s : ℝ) : W := (t,0,s • B)

private theorem speed_line (hp : Seed.Fits p) (t : ℝ) (B : Euclid3) (hb : angular t B = 0)
    (s : ℝ) : pushedSpeed p (line t B s) =
      (s * (radial t B / (2-cos t)), s * (B 2 / (2-cos t))) := by
  have den : angular t (field p (t,0) + s • B) = 2-cos t := by
    unfold angular at hb
    rw [mag_axis hp]
    simp [angular,tangent,coordVec]
    linear_combination (2-cos t)*sin_sq_add_cos_sq t + s * hb
  simp only [line,pushedSpeed,den,Prod.fst_zero,add_zero,one_mul]
  rw [mag_axis hp]
  apply Prod.ext <;> simp [radial,tangent,coordVec] <;> ring

private theorem factor_mag (hp : Seed.Fits p) (t : ℝ) (B : Euclid3) (hb : angular t B = 0) :
    HasDerivAt (pushedMag p ∘ line t B) 0 0 := by
  have hd : HasDerivAt (fun s : ℝ => field p (t,0) + s • B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add (field p (t,0))
  have hq : ‖field p (t,0)‖ ≠ 0 := by
    have hz : ‖field p (t,0)‖ = 2-cos t := by simp [field,position,axis_strength hp]
    rw [hz]
    linarith [cos_le_one t]
  have hh := hd.norm_sq.sqrt (by simp [hq])
  simp only [sqrt_sq (norm_nonneg _),zero_smul, add_zero] at hh
  have ho : ⟪field p (t,0),B⟫ = 0 := by
    rw [mag_axis hp,real_inner_smul_left]
    suffices ⟪tangent t,B⟫ = 0 by simp [this]
    unfold angular at hb
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,
      tangent,coordVec]
    linear_combination hb
  rw [ho] at hh
  simpa [Function.comp_def,pushedMag,line] using hh

private theorem factor_arc (hp : Seed.Fits p) (t : ℝ) (B : Euclid3) (hb : angular t B = 0) :
    HasDerivAt (pushedArc p ∘ line t B) 0 0 := by
  let a := radial t B / (2-cos t)
  let b := B 2 / (2-cos t)
  let V (s : ℝ) := tangent t + (s*a) • circle t + (s*b) • coordVec 2
  have hd : HasDerivAt V ((0:ℝ) • tangent t + a • circle t + b • coordVec 2) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    simpa [V] using (((h.mul_const a).smul_const (circle t)).const_add (tangent t)).fun_add
      ((h.mul_const b).smul_const (coordVec 2))
  have hfun : pushedArc p ∘ line t B = fun s => ‖V s‖ := by
    funext s
    simp only [Function.comp_apply,pushedArc,speed_line hp t B hb]
    simp [line,V,a,b]
  rw [hfun]
  exact length_variation (by simp [V]) hd

private theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : W → E} {t : ℝ} {B : Euclid3} {d : E}
    (hF : ContDiffAt ℝ 1 F (t,0)) (hd : HasDerivAt (F ∘ line t B) d 0) :
    fderiv ℝ F (t,0) (0,0,B) = d := by
  have h : HasDerivAt (line t B) (0,0,B) 0 := by
    unfold line
    simpa using (hasDerivAt_const (0:ℝ) t).prodMk
      ((hasDerivAt_const (0:ℝ) (0:Plane)).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const B))
  have hz : line t B 0 = (t,0) := by simp [line]
  have hfd : DifferentiableAt ℝ F (line t B 0) := by rw [hz]; exact hF.differentiableAt one_ne_zero
  have hc := hfd.hasFDerivAt.comp_hasDerivAt 0 h
  rw [hz] at hc
  exact hc.unique hd

/-- Transverse field corrections change the angular equation at first order,
but the direct response of strength and arclength density vanishes. -/
theorem pushed (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 1 (pushedSpeed p) (t,0) ∧ ContDiffAt ℝ 1 (pushedMag p) (t,0) ∧
    ContDiffAt ℝ 1 (pushedArc p) (t,0) ∧ ∀ B : Euclid3, angular t B = 0 →
    fderiv ℝ (pushedSpeed p) (t,0) (0,0,B) = (radial t B / (2-cos t),B 2 / (2-cos t)) ∧
    fderiv ℝ (pushedMag p) (t,0) (0,0,B) = 0 ∧ fderiv ℝ (pushedArc p) (t,0) (0,0,B) = 0 := by
  obtain ⟨hs,hm,ha⟩ := reg hh hp t
  refine ⟨hs,hm,ha,fun B hb => ⟨along hs ?_,along hm (factor_mag hp t B hb),
    along ha (factor_arc hp t B hb)⟩⟩
  have h := hasDerivAt_id' (0:ℝ)
  simp only [Function.comp_def,speed_line hp t B hb]
  simpa using (h.mul_const (radial t B / (2-cos t))).prodMk (h.mul_const (B 2 / (2-cos t)))

end PlasmaLean.Circular.Construction.Flow
