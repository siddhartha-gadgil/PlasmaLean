/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpecies
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothKernel

/-! # Volume-preserving relativistic transport with a species coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup Average

def electric (x : Space) : Fiber := !₂[x 0, x 1, x 2, 0, 0, 0]

theorem electric_norm (x : Space) : ‖electric x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,electric]

theorem electric_cont : Continuous electric := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℂ)).comp
    (f := fun x => (electric x).ofLp)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [electric] <;> fun_prop

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)

def weight (y : Momentum) : Fiber := q y.1 • electric (V (m y.1) y.2)

include pm in
theorem weight_cont : Continuous (weight m q) := by
  rw [continuous_iff_continuousAt]
  intro y
  have c : Continuous (fun z : Momentum => q y.1 • electric (V (m y.1) z.2)) :=
    (electric_cont.comp ((V_smooth (pm y.1)).continuous.comp continuous_snd)).const_smul (q y.1)
  have h : Continuous (fun z : Momentum => z.1) := continuous_fst
  exact c.continuousAt.congr
    ((h.continuousAt.eventually (isOpen_discrete {_} |>.mem_nhds rfl)).mono
      fun z e => by simp only [weight,show z.1 = y.1 from e])

include pm in
theorem weight_norm (y : Momentum) : ‖weight m q y‖ ≤ ‖q‖ := by
  rw [weight,norm_smul,electric_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (V_bound (pm y.1) y.2)).trans
    (norm_le_pi_norm q y.1)

abbrev Total := Lp ℝ 1 ν

def weighted (f : Total) (z : Phase) : Fiber := f z • weight m q z.2

include pm in
theorem weighted_bound (f : Total) (z : Phase) :
    ‖weighted m q f z‖ ≤ ‖q‖ * ‖f z‖ := by
  rw [weighted,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (weight_norm m q pm _) (norm_nonneg _)

include pm in
theorem weighted_int (f : Total) : Integrable (weighted m q f) ν := by
  refine ((L1.integrable_coeFn f).norm.const_mul ‖q‖).mono' ?_
    (Eventually.of_forall (weighted_bound m q pm f))
  exact (Lp.aestronglyMeasurable f).smul
    ((weight_cont m q pm).comp continuous_snd).aestronglyMeasurable

def observe (f : Total) : Current :=
  (weighted_int m q pm f).integral_prod_left.toL1 _

theorem observe_eq (f : Total) :
    ∀ᵐ x, observe m q pm f x = ∫ y, weighted m q f (x,y) ∂μ :=
  Integrable.coeFn_toL1 _

def currentLinear : Total →ₗ[ℝ] Current where
  toFun := observe m q pm
  map_add' f g := by
    apply Lp.ext
    filter_upwards [observe_eq m q pm (f+g), observe_eq m q pm f, observe_eq m q pm g,
      Lp.coeFn_add (observe m q pm f) (observe m q pm g),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g), (weighted_int m q pm f).prod_right_ae,
      (weighted_int m q pm g).prod_right_ae] with x a b c d e i j
    rw [a,d,Pi.add_apply,b,c,← integral_add i j]
    apply integral_congr_ae
    filter_upwards [e] with y l
    simp only [weighted,l,Pi.add_apply,add_smul]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [observe_eq m q pm (a • f), observe_eq m q pm f,
      Lp.coeFn_smul a (observe m q pm f), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul a f)]
      with x b c d e
    rw [RingHom.id_apply,b,d,Pi.smul_apply,c,← integral_smul]
    apply integral_congr_ae
    filter_upwards [e] with y l
    simp only [weighted,l,Pi.smul_apply,smul_eq_mul,mul_smul]

theorem current_bound (f : Total) : ‖currentLinear m q pm f‖ ≤ ‖q‖ * ‖f‖ := by
  change ‖observe m q pm f‖ ≤ _
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  calc
    _ ≤ ∫ z, ‖weighted m q f z‖ ∂ν := by
      rw [integral_prod _ (weighted_int m q pm f).norm]
      refine integral_mono_ae (L1.integrable_coeFn _).norm
        (weighted_int m q pm f).norm.integral_prod_left ?_
      filter_upwards [observe_eq m q pm f] with x h
      rw [h]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (weighted_int m q pm f).norm
        ((L1.integrable_coeFn f).norm.const_mul _) (weighted_bound m q pm f)

/-- Charge times physical velocity. The Maxwell forcing uses the negative
of this current in the electric components. -/
def current : Total →L[ℝ] Current :=
  (currentLinear m q pm).mkContinuous ‖q‖ (current_bound m q pm)

theorem current_norm : ‖current m q pm‖ ≤ ‖q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (current_bound m q pm)

theorem current_eq (f : Total) :
    ∀ᵐ x, current m q pm f x = ∫ y, f (x,y) • weight m q y ∂μ :=
  observe_eq m q pm f

theorem current_support (f : Total) {S : Set Space}
    (h : ∀ᵐ z ∂ν, z.1 ∉ S → f z = 0) :
    ∀ᵐ x, x ∉ S → current m q pm f x = 0 := by
  filter_upwards [current_eq m q pm f,Measure.ae_ae_of_ae_prod h] with x a b hx
  rw [a]
  exact integral_eq_zero_of_ae (b.mono fun y h' => by simp only [h' hx,zero_smul,Pi.zero_apply])

theorem transported_support (E B : Field) (s t : ℝ) {S T : Set Space}
    (st : ∀ x ∈ S, ∀ y, dist x y ≤ |t - s| → y ∈ T)
    (f : Total) (h : ∀ᵐ z ∂ν, z.1 ∉ S → f z = 0) :
    ∀ᵐ z ∂ν, z.1 ∉ T → transport m q pm E B 1 s t f z = 0 := by
  filter_upwards [transport_ae m q pm E B 1 s t f,
    (preserves m q pm E B t s).quasiMeasurePreserving.ae h] with z a b hz
  rw [a,Function.comp_apply]
  apply b
  intro u
  apply hz (st _ u _ ?_)
  rw [dist_eq_norm,abs_sub_comm]
  exact light (q z.2.1) E B (pm z.2.1) t s (z.1,z.2.2)
