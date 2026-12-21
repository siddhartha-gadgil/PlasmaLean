/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalViscosity

/-! # The pressure equation at every contact point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}


variable {K B : ℝ × ℝ → Space} {t : ℝ}

/-- Subsolutions are tested from above, supersolutions from below.
At lower contact, domination supplies the opposite inequality as well. -/
def PressureTests (K B : ℝ × ℝ → Space) (t : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ (q : ℝ × ℝ) (G : ℝ × ℝ → ℝ), DifferentiableAt ℝ G q → G q = F q →
    ((∀ᶠ x in 𝓝 q, F x ≤ G x) → ‖surfaceGrad K G q‖^2 ≤ ‖B q‖^2 + 2*t) ∧
    ((∀ᶠ x in 𝓝 q, G x ≤ F x) → ‖surfaceGrad K G q‖^2 = ‖B q‖^2 + 2*t)

theorem ViscosityEikonal.pressure_tests (h : ViscosityEikonal (pressureMetric K B t) F)
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) (ht : 0 ≤ t)
    (ca : Continuous (pressureMetric K B t)) (dom : Dominated (pressureMetric K B t) F) :
    PressureTests K B t F := by
  intro q G dg e
  obtain ⟨sub,sup⟩ := h.2 q G dg e
  have r : 0 ≤ ‖B q‖^2 + 2*t := by positivity
  constructor
  · intro above
    obtain ⟨⟨v,hv⟩,dual⟩ := surfaceGrad_spec (F := G) (hi q)
    have le := sub above v
    rw [← dual,pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),
      hv,real_inner_self_eq_norm_sq,sq] at le
    rcases (norm_nonneg (surfaceGrad K G q)).eq_or_lt with z|p
    · rwa [← z,zero_pow (by norm_num)]
    exact (Real.le_sqrt (norm_nonneg _) r).mp (le_of_mul_le_mul_right le p)
  · intro below
    have le := dominated_lower ca dom dg e below
    have sat := sup below
    simp only [pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at le sat
    rw [eikonal_gradient (hi q) (sqrt_nonneg _) le sat,Real.sq_sqrt r]

variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem TraceForm.viscosity (b : TraceForm (torusMap R z) B 1 m) (emb : EmbeddedTorus R z)
    (ht : 0 ≤ t) :
    let K := torusMap R z
    let A := pressureMetric K B t
    ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧
      PeriodLift A (criticalPeriod A) F ∧ ViscosityEikonal A F ∧ PressureTests K B t F ∧
      ∀ q, DifferentiableAt ℝ F q → ‖surfaceGrad K F q‖^2 = ‖B q‖^2 + 2*t := by
  intro K A
  obtain ⟨ca,px,pt,_⟩ := pressureMetric_regular emb b ht
  obtain ⟨F,hf,sol⟩ := critical_viscosity ca px pt (b.critical emb ht).1
  obtain ⟨_,bound⟩ := bounded_metric ca px pt
  have tests := sol.pressure_tests emb.immersion ht ca hf.1
  exact ⟨F,_,hf.1.lipschitz bound,hf,sol,tests,fun q df =>
    (tests q F df rfl).2 (Eventually.of_forall fun _ => le_rfl)⟩

/-- The representative O records only values on the torus. Neither differentiability
of O nor any field equation in the exterior volume is claimed. -/
theorem IrrationalTorus.viscosity_pressure (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {L μ pi po : ℝ} (hl : 0 < L) (hp : 0 < μ) (jump : po < pi) :
    let K := torusMap R z
    let B := fun q => L • target p (K q)
    let t := μ*(pi-po)
    let m := criticalPeriod (pressureMetric K B t)
    L*(4*π) < m ∧ (∀ Y l, ExactPressureTrace K B Y t l → l = m) ∧
    ∃ (O : Space → Space) (F : ℝ × ℝ → ℝ) (C : NNReal),
      LipschitzWith C F ∧ ViscosityEikonal (pressureMetric K B t) F ∧ PressureTests K B t F ∧
      (∀ q, DifferentiableAt ℝ F q → pi + ‖B q‖^2/(2*μ) = po + ‖O (K q)‖^2/(2*μ)) ∧
      (∀ x u, F (x+2*π,u) = F (x,u)) ∧
      (∀ x u, F (x,u+2*π) = F (x,u)+m) ∧
      (∀ q, O (K q) = surfaceGrad K F q ∧ O (K q) ∈ range (fderiv ℝ K q)) ∧
      (∀ u, IntervalIntegrable (fun x =>
        ⟪O (poloidalLoop R z u x),deriv (poloidalLoop R z u) x⟫) volume (-π) π) ∧
      (∀ᵐ u : ℝ, loopCurrent μ O R z u = 0) ∧
      (∀ᵐ q ∂volume.prod volume, DifferentiableAt ℝ F q ∧
        pi + ‖B q‖^2/(2*μ) = po + ‖O (K q)‖^2/(2*μ)) := by
  intro K B t m
  have emb := h.2.2.2.2.1
  have b : TraceForm K B 1 (L*(4*π)) := (h.seed_form hh).smul L
  have pos : 0 < t := mul_pos hp (sub_pos.mpr jump)
  obtain ⟨F,C,lip,⟨_,fx,ft⟩,sol,tests,law⟩ := b.viscosity emb pos.le
  obtain ⟨gx,gt⟩ := surfaceGrad_periodic (K := K)
    (fun x u => by simpa [K] using emb.torusMap_add_θ (x,u))
    (fun x u => by simpa [K] using emb.torusMap_add_φ (x,u)) fx ft
  have tan := fun q => (surfaceGrad_spec (F := F) (emb.immersion q)).1
  have dual := fun q => (surfaceGrad_spec (F := F) (emb.immersion q)).2
  have pol := (lift_integrals_ae lip fx ft).1
  obtain ⟨O,tr⟩ := ambient_trace emb gx gt
  have bal (q) (df : DifferentiableAt ℝ F q) :
      pi + ‖B q‖^2/(2*μ) = po + ‖O (K q)‖^2/(2*μ) := by
    rw [show O (K q) = _ from tr q,law q df]
    unfold t
    field_simp
    ring
  refine ⟨b.critical_gt emb pos (by positivity),fun _ _ y => y.critical emb b pos,
    O,F,C,lip,sol,tests,bal,fx,ft,fun q => ⟨tr q,(tr q).symm ▸ tan q⟩,?_⟩
  have eq (u : ℝ) : (fun x => ⟪O (poloidalLoop R z u x),deriv (poloidalLoop R z u) x⟫) =
      fun x => fderiv ℝ F (x,u) (1,0) := by
    funext x
    have d : HasDerivAt (fun v => (v,u)) (1,0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x u)
    have dk : HasDerivAt (torusMap R z ∘ fun v => (v,u))
        (fderiv ℝ K (x,u) (1,0)) x :=
      ((emb.contDiff_torusMap.differentiable (by norm_num) (x,u)).hasFDerivAt).comp_hasDerivAt x d
    change HasDerivAt (poloidalLoop R z u) _ x at dk
    rw [dk.deriv,← dual,← tr]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [eq]
    apply (intervalIntegrable_const (c := (C:ℝ)*‖((1,0) : ℝ × ℝ)‖)).mono_fun
    · have ev := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.measurable
      exact (ev.comp ((measurable_fderiv ℝ F).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (C:ℝ)*‖((1,0) : ℝ × ℝ)‖)]
      exact ((fderiv ℝ F (x,u)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))
  · filter_upwards [pol] with u hu
    unfold loopCurrent poloidalCirculation lineIntegral
    rw [eq,hu,zero_div]
  · filter_upwards [lip.ae_differentiableAt] with q df
    exact ⟨df,bal q df⟩

end PlasmaLean.Circular.Construction.Flow
