/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FormFluxSurfacePeriods

/-! # Transport of circulation along a periodic deformation in a vacuum region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Vacuum Forms Fields Real
open scoped RealInnerProductSpace

/-- The pullback calculation from FormFluxSurfacePeriods works for an arbitrary
two-parameter family, without the cylindrical coordinate hypothesis. -/
private theorem global_period {U : Set Space} {B : Space → Space}
    (vac : VacuumField U B) (hUo : IsOpen U)
    {K : ℝ × ℝ → Space} (hK : ContDiff ℝ 2 K)
    (per : ∀ s t, K (s,t+2*π) = K (s,t)) (hU : ∀ p, K p ∈ U) :
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (K (1,t))) (deriv (fun u => K (1,u)) t)) =
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (K (0,t))) (deriv (fun u => K (0,u)) t)) := by
  let W := fun p => (innerSL ℝ (B (K p))).comp (fderiv ℝ K p)
  have hB : ContDiffOn ℝ 1 B U := vac.contDiffOn.of_le (by norm_num)
  have d : Differentiable ℝ W := fun p => by
    have hK1 : DifferentiableAt ℝ (K) p := hK.differentiable (by norm_num) p
    have hBd : DifferentiableAt ℝ B (K p) :=
      (hB.contDiffAt (hUo.mem_nhds (hU p))).differentiableAt one_ne_zero
    have hDK : DifferentiableAt ℝ (fderiv ℝ (K)) p :=
      (hK.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have h1 : DifferentiableAt ℝ (fun q => innerSL ℝ (B (K q))) p :=
      (innerSL ℝ).differentiableAt.comp p (hBd.comp p hK1)
    exact h1.clm_comp hDK
  have dd (p x y : ℝ × ℝ) :
      fderiv ℝ (W) p x y =
        ⟪B (K p), fderiv ℝ (fderiv ℝ (K)) p x y⟫ +
          ⟪fderiv ℝ B (K p) (fderiv ℝ (K) p x),
            fderiv ℝ (K) p y⟫ := by
    have hK1 : DifferentiableAt ℝ (K) p := hK.differentiable (by norm_num) p
    have hBd : DifferentiableAt ℝ B (K p) :=
      (hB.contDiffAt (hUo.mem_nhds (hU p))).differentiableAt one_ne_zero
    have hDK : DifferentiableAt ℝ (fderiv ℝ (K)) p :=
      (hK.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have h1 : HasFDerivAt (fun q => B (K q))
        ((fderiv ℝ B (K p)).comp (fderiv ℝ (K) p)) p :=
      hBd.hasFDerivAt.comp p hK1.hasFDerivAt
    have h2 := hDK.hasFDerivAt.clm_apply (hasFDerivAt_const y p)
    have h3 := h1.inner ℝ h2
    have h4 : fderiv ℝ (W) p x y
        = fderiv ℝ (fun q => W q y) p x := by
      rw [fderiv_clm_apply (d p) (differentiableAt_const y)]
      simp
    rw [h4]
    have h5 : (fun q => W q y)
        = fun q => ⟪B (K q), fderiv ℝ (K) q y⟫ := rfl
    rw [h5, h3.fderiv]
    simp [fderivInnerCLM_apply]
  have sym (p x y : ℝ × ℝ) : fderiv ℝ W p x y = fderiv ℝ W p y x := by
    have hs : IsSymmSndFDerivAt ℝ K p :=
      hK.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [dd,dd p y x,hs.eq x y,inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero _ (hU p))]
  obtain ⟨χ,hχ⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ d.differentiableOn (fun p _ => sym p)
  have fχ (p) := hχ p (mem_univ _)
  have wk (p : ℝ × ℝ) : W (p + (0,2*π)) = W p := by
    have k (q : ℝ × ℝ) : K (q + (0,2*π)) = K q := by
      rcases q with ⟨s,t⟩
      simpa using per s t
    have fk := ((hK.differentiable (by norm_num) (p+(0,2*π))).hasFDerivAt).comp p
      ((hasFDerivAt_id p).add_const ((0,2*π) : ℝ × ℝ))
    rw [show K ∘ (fun x => id x + (0,2*π)) = K from funext k] at fk
    have e : fderiv ℝ K p = fderiv ℝ K (p+(0,2*π)) := fk.fderiv
    unfold W
    rw [k,← e]
  have calcInt (s : ℝ) :
      (∫ t in (0:ℝ)..2*π, inner ℝ (B (K (s,t))) (deriv (fun u => K (s,u)) t)) =
      χ (s,2*π) - χ (s,0) := by
    have path (t : ℝ) : HasDerivAt (fun u => (s,u)) (0,1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
    have eq (t) : deriv (fun u => K (s,u)) t = fderiv ℝ K (s,t) (0,1) :=
      (((hK.differentiable (by norm_num) (s,t)).hasFDerivAt).comp_hasDerivAt t (path t)).deriv
    simp_rw [eq]
    have hc : Continuous fun t : ℝ => W (s,t) (0,1) :=
      (d.continuous.comp (by fun_prop : Continuous fun t : ℝ => (s,t))).clm_apply continuous_const
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => χ (s,t))
      (fun t _ => (fχ (s,t)).comp_hasDerivAt t (path t)) (hc.intervalIntegrable _ _)
  rw [calcInt,calcInt]
  simpa using potential_add_sub_const fχ wk (1,0) (0,0)

/-- Use a smooth parametrization of the closed unit interval by the whole line
so that the Poincaré lemma applies on the whole parameter plane. -/
theorem periodic_homotopy {Ω : Set Space} {B : Space → Space}
    (vac : VacuumField Ω B) (op : IsOpen Ω)
    {H : ℝ × ℝ → Space} (ch : ContDiff ℝ 2 H)
    (per : ∀ s t, H (s,t+2*π) = H (s,t))
    (mem : ∀ s ∈ Icc (0:ℝ) 1, ∀ t, H (s,t) ∈ Ω) :
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (H (1,t))) (deriv (fun u => H (1,u)) t)) =
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (H (0,t))) (deriv (fun u => H (0,u)) t)) := by
  let a := fun s : ℝ => (1 - cos (π*s))/2
  have m (s) : a s ∈ Icc (0:ℝ) 1 := by
    unfold a
    exact ⟨by linarith [cos_le_one (π*s)],by linarith [neg_one_le_cos (π*s)]⟩
  have c : ContDiff ℝ 2 (fun p : ℝ × ℝ => H (a p.1,p.2)) :=
    ch.comp (by unfold a; fun_prop : ContDiff ℝ 2 (fun p : ℝ × ℝ => (a p.1,p.2)))
  simpa [a] using global_period vac op c (fun s t => per (a s) t)
    (fun p => mem _ (m p.1) p.2)

end PlasmaLean.Circular.CoilControl
