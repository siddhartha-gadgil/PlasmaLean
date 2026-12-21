/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianAxis
public import PlasmaLean.Design.CircularVelocity
public import PlasmaLean.Theory.Fields.FormFluxSurfacePeriods

/-! # Periodic potential for the field with the longitude period removed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Vacuum Forms Fields Real
open scoped RealInnerProductSpace

def tubeParams (δ : ℝ) : Set (ℝ × ℝ × ℝ) := {p | p.2.1^2 + p.2.2^2 < δ^2}

def tubePoint (p : ℝ × ℝ × ℝ) := Axis.position p.1 p.2.1 p.2.2

theorem tube_open (δ : ℝ) : IsOpen (tubeParams δ) :=
  isOpen_lt (by fun_prop) continuous_const

theorem tube_convex (δ : ℝ) : Convex ℝ (tubeParams δ) := by
  intro p hp q hq a b ha hb e
  have sq (x y : ℝ) : (a*x + b*y)^2 ≤ a*x^2 + b*y^2 := by
    have he : b = 1-a := by linarith
    have k : a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by rw [he]; ring
    exact sub_nonneg.mp (k.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)))
  simp only [tubeParams, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add,smul_eq_mul] at *
  have h : a * (p.2.1^2 + p.2.2^2) + b * (q.2.1^2 + q.2.2^2) < a*δ^2 + b*δ^2 := by
    rcases ha.eq_or_lt with h | h
    · rw [← h] at e ⊢
      simpa [show b = 1 by linarith]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h)
      (mul_le_mul_of_nonneg_left hq.le hb)
  rw [← add_mul,e,one_mul] at h
  linarith [sq p.2.1 q.2.1,sq p.2.2 q.2.2]

private theorem primitive {K : ℝ × ℝ × ℝ → Space} (hK : ContDiff ℝ 2 K) {U : Set Space} {B : Space → Space}
    (vac : VacuumField U B) {δ : ℝ} (hU : ∀ p ∈ tubeParams δ, K p ∈ U) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ∀ p ∈ tubeParams δ,
      HasFDerivAt g ((innerSL ℝ (B (K p))).comp (fderiv ℝ K p)) p := by
  have hUo := vac.isOpen
  let W := fun p => (innerSL ℝ (B (K p))).comp (fderiv ℝ K p)
  have hB : ContDiffOn ℝ 1 B U := vac.contDiffOn.of_le (by norm_num)
  have d : ∀ p ∈ tubeParams δ, DifferentiableAt ℝ W p := fun p hp => by
    have hK1 : DifferentiableAt ℝ (K) p := hK.differentiable (by norm_num) p
    have hBd : DifferentiableAt ℝ B (K p) :=
      (hB.contDiffAt (hUo.mem_nhds (hU p hp))).differentiableAt one_ne_zero
    have hDK : DifferentiableAt ℝ (fderiv ℝ (K)) p :=
      (hK.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have h1 : DifferentiableAt ℝ (fun q => innerSL ℝ (B (K q))) p :=
      (innerSL ℝ).differentiableAt.comp p (hBd.comp p hK1)
    exact h1.clm_comp hDK
  have dd (p : ℝ × ℝ × ℝ) (hp : p ∈ tubeParams δ) (x y : ℝ × ℝ × ℝ) :
      fderiv ℝ (W) p x y =
        ⟪B (K p), fderiv ℝ (fderiv ℝ (K)) p x y⟫ +
          ⟪fderiv ℝ B (K p) (fderiv ℝ (K) p x),
            fderiv ℝ (K) p y⟫ := by
    have hK1 : DifferentiableAt ℝ (K) p := hK.differentiable (by norm_num) p
    have hBd : DifferentiableAt ℝ B (K p) :=
      (hB.contDiffAt (hUo.mem_nhds (hU p hp))).differentiableAt one_ne_zero
    have hDK : DifferentiableAt ℝ (fderiv ℝ (K)) p :=
      (hK.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have h1 : HasFDerivAt (fun q => B (K q))
        ((fderiv ℝ B (K p)).comp (fderiv ℝ (K) p)) p :=
      hBd.hasFDerivAt.comp p hK1.hasFDerivAt
    have h2 := hDK.hasFDerivAt.clm_apply (hasFDerivAt_const y p)
    have h3 := h1.inner ℝ h2
    have h4 : fderiv ℝ (W) p x y
        = fderiv ℝ (fun q => W q y) p x := by
      rw [fderiv_clm_apply (d p hp) (differentiableAt_const y)]
      simp
    rw [h4]
    have h5 : (fun q => W q y)
        = fun q => ⟪B (K q), fderiv ℝ (K) q y⟫ := rfl
    rw [h5, h3.fderiv]
    simp [fderivInnerCLM_apply]
  have sym (p : ℝ × ℝ × ℝ) (hp : p ∈ tubeParams δ) (x y : ℝ × ℝ × ℝ) : fderiv ℝ W p x y = fderiv ℝ W p y x := by
    have hs : IsSymmSndFDerivAt ℝ K p :=
      hK.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [dd p hp,dd p hp y x,hs.eq x y,inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero _ (hU p hp))]
  exact (tube_convex δ).exists_forall_hasFDerivAt_of_fderiv_symmetric (tube_open δ)
    (fun p hp => (d p hp).differentiableWithinAt) sym

theorem chart_primitive {Φ : ℝ × ℝ × ℝ → Space} (sm : ContDiff ℝ 2 Φ)
    (period : ∀ p, Φ (p + (2*π,0,0)) = Φ p)
    (axeq : ∀ t, Φ (t,0,0) = Axis.circle t) {Ω : Set Space} {B : Space → Space} {δ : ℝ}
    (vac : VacuumField Ω B) (pos : 0 < δ)
    (mem : ∀ φ x y, x^2 + y^2 < δ^2 → Φ (φ,x,y) ∈ Ω)
    (zero : axisPeriod B = 0) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, (∀ p ∈ tubeParams δ,
      HasFDerivAt g ((innerSL ℝ (B (Φ p))).comp (fderiv ℝ Φ p)) p) ∧
      ∀ φ x y, x^2 + y^2 < δ^2 → g (φ+2*π,x,y) = g (φ,x,y) := by
  obtain ⟨g,d⟩ := primitive sm (δ := δ) vac (fun p hp => mem _ _ _ hp)
  refine ⟨g,d,?_⟩
  let v : ℝ × ℝ × ℝ := (2*π,0,0)
  let W := fun p => (innerSL ℝ (B (Φ p))).comp (fderiv ℝ Φ p)
  have per (p) : Φ (p + v) = Φ p := period p
  have eq (p) : W (p+v) = W p := by
    have fk := ((sm.differentiable (by norm_num) (p+v)).hasFDerivAt).comp p
      ((hasFDerivAt_id p).add_const v)
    rw [show Φ ∘ (fun x => id x + v) = Φ from funext per] at fk
    have e : fderiv ℝ Φ p = fderiv ℝ Φ (p+v) := fk.fderiv
    unfold W
    rw [per,← e]
  have dd (p) (hp : p ∈ tubeParams δ) :
      HasFDerivAt (fun q => g (q+v) - g q) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := by
    have h : HasFDerivAt (fun q => g (q+v)) (W (p+v)) p :=
      (hasFDerivAt_comp_add_right v).2 (d _ (by simpa [tubeParams,v] using hp))
    rw [eq] at h
    simpa only [W,sub_self, Pi.sub_def] using h.sub (d _ hp)
  have ax (t : ℝ) : (t,0,0) ∈ tubeParams δ := by simp [tubeParams,sq_pos_of_pos pos]
  have hd (t) : HasDerivAt (fun u : ℝ => g (u,0,0))
      (inner ℝ (B (Axis.circle t)) (Axis.tangent t)) t := by
    have l : HasDerivAt (fun u : ℝ => (u,(0:ℝ),(0:ℝ))) (1,0,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t ((0:ℝ),(0:ℝ)))
    have a := ((sm.differentiable (by norm_num) (t,0,0)).hasFDerivAt).comp_hasDerivAt t l
    rw [show Φ ∘ (fun u : ℝ => (u,0,0)) = Axis.circle from funext axeq] at a
    have k := (d _ (ax t)).comp_hasDerivAt t l
    rw [ContinuousLinearMap.comp_apply,a.unique (Axis.circle_deriv t),axeq] at k
    exact k
  have cb : Continuous (fun t => B (Axis.circle t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : Axis.circle t ∈ Ω := axeq t ▸ mem t 0 0 (ax t)
    exact (vac.contDiffOn.continuousOn.continuousAt (vac.isOpen.mem_nhds h)).comp
      (Axis.circle_deriv t).continuousAt
  have ct : Continuous Axis.tangent := by unfold Axis.tangent; fun_prop
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*π) (fun t _ => hd t) ((cb.inner ct).intervalIntegrable _ _)
  have z : g (2*π,0,0) - g (0,0,0) = 0 := integral.symm.trans zero
  intro φ x y h
  have step := (tube_convex δ).is_const_of_fderivWithin_eq_zero
    (fun p hp => (dd p hp).differentiableAt.differentiableWithinAt)
    (fun p hp => by rw [fderivWithin_of_isOpen (tube_open δ) hp,(dd p hp).fderiv])
    (show (φ,x,y) ∈ tubeParams δ from h) (ax 0)
  apply sub_eq_zero.mp
  simpa only [v,Prod.mk_add_mk,add_zero,zero_add,z] using step

theorem tube_primitive {Ω : Set Space} {B : Space → Space} {δ : ℝ}
    (vac : VacuumField Ω B) (pos : 0 < δ)
    (mem : ∀ φ x y, x^2 + y^2 < δ^2 → Axis.position φ x y ∈ Ω)
    (zero : axisPeriod B = 0) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, (∀ p ∈ tubeParams δ,
      HasFDerivAt g ((innerSL ℝ (B (tubePoint p))).comp (fderiv ℝ tubePoint p)) p) ∧
      ∀ φ x y, x^2 + y^2 < δ^2 → g (φ+2*π,x,y) = g (φ,x,y) := by
  exact chart_primitive (Φ := tubePoint)
    (by unfold tubePoint Axis.position Axis.circle; fun_prop)
    (by intro p; simp [tubePoint,Axis.position,Axis.circle])
    (by intro t; simp [tubePoint,Axis.position]) vac pos mem zero

end PlasmaLean.Circular.CoilControl
