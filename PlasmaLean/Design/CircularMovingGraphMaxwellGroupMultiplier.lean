/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupSymbol

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

theorem act_meas (A : Space → Fiber →L[ℂ] Fiber) (h : Continuous A) (u : State) :
    AEStronglyMeasurable (fun ξ => A ξ (u ξ)) volume :=
  (show Continuous (fun p : Space × Fiber => A p.1 p.2) from
    (h.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))

theorem act_mem (t : ℝ) (u : State) :
    MemLp (fun ξ => mode ξ t (u ξ)) 2 volume :=
  (Lp.memLp u).of_le (act_meas _ (mode_cont t) u) (ae_of_all _ fun _ => (mode_norm _ _ _).le)

def act (t : ℝ) (u : State) : State := (act_mem t u).toLp _

theorem act_ae (t : ℝ) (u : State) :
    ∀ᵐ ξ, act t u ξ = mode ξ t (u ξ) := (act_mem t u).coeFn_toLp

def multiplier (t : ℝ) : State →ₗᵢ[ℂ] State where
  toFun := act t
  map_add' u v := by
    apply Lp.ext
    filter_upwards [act_ae t (u+v),act_ae t u,act_ae t v,Lp.coeFn_add u v,
      Lp.coeFn_add (act t u) (act t v)] with ξ a b c d e
    rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c,map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [act_ae t (c • u),act_ae t u,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (act t u)] with ξ a b d e
    simp only [RingHom.id_apply,a,d,e,Pi.smul_apply,b,map_smul]
  norm_map' u := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [act_ae t u] with ξ e
    change ‖act t u ξ‖ = _
    rw [e,mode_norm]

theorem act_zero (u : State) : act 0 u = u := by
  apply Lp.ext
  filter_upwards [act_ae 0 u] with ξ e
  rw [e,mode_zero]; rfl

theorem act_add (s t : ℝ) (u : State) : act (s+t) u = act s (act t u) := by
  apply Lp.ext
  filter_upwards [act_ae (s+t) u,act_ae s (act t u),act_ae t u] with ξ a b d
  rw [a,b,d,mode_add]; rfl

theorem sq_int (u : State) : Integrable (fun ξ => ‖u ξ‖^2) := by
  simpa using (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)

theorem l2lim {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → State} {v : State} {f : ι → Space → Fiber}
    (e : ∀ᶠ t in l, ∀ᵐ ξ, u t ξ = f t ξ)
    (lim : ∀ᵐ ξ, Tendsto (fun t => f t ξ) l (𝓝 (v ξ)))
    {b : Space → ℝ} (i : Integrable b)
    (bd : ∀ᶠ t in l, ∀ᵐ ξ, ‖f t ξ - v ξ‖^2 ≤ b ξ) :
    Tendsto u l (𝓝 v) := by
  let F (t : ι) (ξ : Space) := ‖f t ξ-v ξ‖^2
  have m (t) (a : ∀ᵐ ξ, u t ξ = f t ξ) :
      (fun ξ => ‖(u t-v : State) ξ‖^2) =ᵐ[volume] F t := by
    filter_upwards [a,Lp.coeFn_sub (u t) v] with ξ h z
    rw [z,Pi.sub_apply,h]
  have j : Tendsto (fun t => ∫ ξ, F t ξ) l (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ i ?_
    · filter_upwards [e] with t a
      exact (sq_int _).aestronglyMeasurable.congr (m t a)
    · filter_upwards [bd] with t a
      filter_upwards [a] with ξ h
      simpa [F,Real.norm_eq_abs] using h
    filter_upwards [lim] with ξ h
    simpa [F] using ((h.sub_const (v ξ)).norm.pow 2)
  rw [integral_zero] at j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k := j.sqrt
  rw [Real.sqrt_zero] at k
  apply k.congr'
  filter_upwards [e] with t a
  rw [← integral_congr_ae (m t a)]
  simp_rw [← real_inner_self_eq_norm_sq,← L2.inner_def,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem act_cont (u : State) : Continuous fun t => act t u := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine l2lim (f := fun s ξ => mode ξ s (u ξ))
    (Eventually.of_forall fun s => act_ae s u) ?_ ((sq_int u).const_mul 4) ?_
  · filter_upwards [act_ae t u] with ξ a
    rw [a]
    exact (mode_deriv ξ (u ξ) t).continuousAt
  filter_upwards with s
  filter_upwards [act_ae t u] with ξ a
  rw [a]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [mode_norm,mode_norm]
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
