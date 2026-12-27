/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetDerivative
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeakGauss
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone

/-! # Uniform local bounds at a fixed momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CapLocal

def slab (L : ℝ) : Set Species.Momentum := univ ×ˢ closedBall 0 L

theorem slab_compact (L : ℝ) : IsCompact (slab L) :=
  isCompact_univ.prod (isCompact_closedBall ..)

def ceiling (q : Fin 6 → ℝ) (A L : ℝ) := Species.μ.real (slab L) * (A * ‖q‖)

theorem ceiling_pos (q : Fin 6 → ℝ) {A : ℝ} (p : 0 ≤ A) (L : ℝ) :
    0 ≤ ceiling q A L := mul_nonneg measureReal_nonneg (by positivity)

theorem bounded_moments (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) {A L : ℝ}
    {w : Total} (h : Box A w) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → w z = 0) :
    ∀ᵐ x, |Species.density q w x| ≤ ceiling q A L ∧ ‖current m q pm w x‖ ≤ ceiling q A L := by
  let g := (slab L).indicator (fun _ => A * ‖q‖)
  have i : Integrable g Species.μ := by
    apply (integrable_indicator_iff (slab_compact L).measurableSet).mpr
    exact integrableOn_const (slab_compact L).measure_lt_top.ne
  have e : ∫ y, g y ∂Species.μ = ceiling q A L := by
    unfold g
    rw [integral_indicator (slab_compact L).measurableSet,setIntegral_const,smul_eq_mul]
    rfl
  filter_upwards [current_eq m q pm w,Measure.ae_ae_of_ae_prod h,
    Measure.ae_ae_of_ae_prod off] with x f a b
  rw [Species.density,f,← Real.norm_eq_abs,← e]
  have j : ∀ᵐ y ∂Species.μ, ‖w (x,y)‖ * ‖q‖ ≤ g y := by
    filter_upwards [a,b] with y l r
    by_cases o : y ∈ slab L
    · rw [show g y = A * ‖q‖ from indicator_of_mem o _,Real.norm_of_nonneg l.1]
      exact mul_le_mul_of_nonneg_right l.2 (norm_nonneg _)
    rw [show g y = 0 from indicator_of_notMem o _,r (fun h => o ⟨mem_univ _,h⟩)]
    simp
  constructor
  · apply norm_integral_le_of_norm_le i
    filter_upwards [j] with y d
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm q y.1) (norm_nonneg _)).trans d
  apply norm_integral_le_of_norm_le i
  filter_upwards [j] with y d
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (weight_norm m q pm y) (norm_nonneg _)).trans d

variable (k : MaxwellGroup.Kernel)

theorem kernel_int : Integrable (fun x => ‖k.f x‖) :=
  (k.smooth.continuous.integrable_of_hasCompactSupport k.compact).norm

theorem source_cap (mass : (∫ x, ‖k.f x‖) ≤ 1) {J : Current} {B : ℝ} (p : 0 ≤ B)
    (b : ∀ᵐ x, ‖J x‖ ≤ B) : ∀ᵐ x, ‖k.source J x‖ ≤ B := by
  filter_upwards [k.source_ae J] with x e
  rw [e]
  have i := ((integrable_comp_sub_left (fun z => ‖k.f z‖) x).mpr (kernel_int k)).mul_const B
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards [b] with y h
    rw [norm_smul]
    gcongr
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖k.f z‖)]
  exact mul_le_of_le_one_left p mass

theorem local_cap (a : Space) {R S : ℝ} (l : R ≤ S) {U : MaxwellGroup.State}
    {B : ℝ} (p : 0 ≤ B) (b : ∀ᵐ x, ‖U x‖ ≤ B) :
    ‖localization a R U‖ ≤ Real.sqrt (volume.real (ball a S)) * B := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [local_norm,ballEnergy,mul_pow,Real.sq_sqrt measureReal_nonneg]
  have i : IntegrableOn (fun _ : Space => B^2) (ball a S) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    (i.mono_set (ball_subset_ball l)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae b] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine (setIntegral_mono_set i (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hx => ball_subset_ball l hx)).trans ?_
  rw [setIntegral_const,smul_eq_mul]

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N A L : ℝ}
    {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {u : History T} {f : ℝ → Total} {F : ℝ → Total → Total}

theorem local_field (v : Evolution m q pm k p D ρ M N F x₀ u₀ u f)
    (mass : (∫ x, ‖k.f x‖) ≤ 1) (pos : 0 ≤ A) (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ A)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0)
    (a : Space) (R : ℝ) (t : MaxwellGroup.Window T) :
    ‖localization a R (u t)‖ ≤ ‖localization a (R+T) u₀‖ +
      T * (Real.sqrt (volume.real (ball a (R+T))) * ceiling q A L) := by
  let J := emission m q pm T v.equation.cont
  let G := extend p (k.drive J)
  have i : IntervalIntegrable G volume 0 t.val := (extend_cont p _).intervalIntegrable _ _
  have h := t.property
  rw [v.field.equation t]
  have y := finite_speed_forced a (R+T) u₀ h.1 i
  have d : ‖localization a R (forced u₀ G t.val)‖ ≤
      ‖localization a (R+T-t.val) (forced u₀ G t.val)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [localized a R (forced u₀ G t.val),localized a (R+T-t.val)
      (forced u₀ G t.val)] with x e j
    change ‖localize _ _ _ x‖ ≤ ‖localize _ _ _ x‖
    rw [e,j]
    by_cases l : x ∈ ball a R
    · rw [indicator_of_mem l,indicator_of_mem (ball_subset_ball (show R ≤ R+T-t.val by
        linarith [h.2]) l)]
    simp [l]
  refine (d.trans y).trans (add_le_add_right ?_ _)
  have B := ceiling_pos q pos L
  let C := Real.sqrt (volume.real (ball a (R+T))) * ceiling q A L
  have cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∫ _ in (0:ℝ)..t.val, C := by
      apply intervalIntegral.integral_mono_on h.1 (localized_int a (R+T) i)
        intervalIntegrable_const
      intro r hr
      let s := projIcc 0 T p r
      have b := bounded_moments m q pm ((v.box s.val s.property).mono
        (cap _ s.property)) (off _ s.property)
      change ‖localization a (R+T-r) (-k.source (current m q pm (f s.val)))‖ ≤ C
      rw [map_neg,norm_neg]
      exact local_cap a (sub_le_self _ hr.1) B
        (source_cap k mass B (b.mono fun _ x => x.2))
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right h.2 cp

end CapLocal
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
