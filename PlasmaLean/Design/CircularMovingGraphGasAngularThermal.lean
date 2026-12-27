/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasAngularPolar

/-! # Integrated thermal entropy gap without a finite reference volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem mix_vanish {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x) (k : Turn) (x : Ω)
    (z : angularMix f x = 0) : f k x = 0 := by
  have b := Finset.single_le_sum (f := fun j => f j x) (fun j _ => pf j x)
    (Finset.mem_univ k)
  unfold angularMix at z
  linarith [pf k x]

omit [MeasurableSpace Ω] in
private theorem angularKL_bounds {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    (k : Turn) (x : Ω) : 0 ≤ entropy (f k x) (angularMix f x) ∧
      entropy (f k x) (angularMix f x) ≤ f k x * Real.log 6 + angularMix f x := by
  by_cases g : angularMix f x = 0
  · simp [g,mix_vanish pf k x g,entropy]
  have p := lt_of_le_of_ne
    (show 0 ≤ angularMix f x from div_nonneg
      (Finset.sum_nonneg fun i _ => pf i x) (by norm_num)) (Ne.symm g)
  constructor
  · simpa using dual (pf k x) p 0
  unfold entropy
  rcases (pf k x).eq_or_lt with e|e
  · simp [← e]
  have l : f k x / angularMix f x ≤ 6 := by
    rw [div_le_iff₀ p]
    unfold angularMix
    linarith [Finset.single_le_sum (f := fun j => f j x) (fun j _ => pf j x)
      (Finset.mem_univ k)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos e p) l) e.le]

/-- The divergence to the mixture is integrable even on an unbounded
vessel and without any integrability assumption on log density. -/
theorem angularKL_integrable {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    (hf : ∀ k, Integrable (f k) μ) (k : Turn) :
    Integrable (fun x => entropy (f k x) (angularMix f x)) μ := by
  have hg : Integrable (angularMix f) μ :=
    (integrable_finsetSum _ (fun i _ => hf i)).div_const _
  have a := (hf k).aestronglyMeasurable
  have c := hg.aestronglyMeasurable
  exact ((hf k).mul_const (Real.log 6) |>.add hg).mono_nonneg
    (((a.mul (a.aemeasurable.div c.aemeasurable).log.aestronglyMeasurable).sub a).add c)
    (ae_of_all _ fun x => (angularKL_bounds pf k x).1)
    (ae_of_all _ fun x => (angularKL_bounds pf k x).2)

omit [MeasurableSpace Ω] in
private theorem thermal_gap {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    {b : ℝ} (pb : 0 < b) (T m : ℝ) (v : Space) (x : Ω) :
    thermal T b m (angularMix f x) v =
      ((∑ i, thermal T b m (f i x) v) -
        T * ∑ i, entropy (f i x) (angularMix f x))/6 := by
  have hr : thermalRef T b m v ≠ 0 := (mul_pos pb (Real.exp_pos _)).ne'
  have e (i : Turn) : thermal T b m (f i x) v =
      T*entropy (f i x) (angularMix f x) +
      T*(f i x*Real.log (angularMix f x/thermalRef T b m v)-angularMix f x) := by
    by_cases z : f i x = 0
    · simp [z,entropy]
    have hg : angularMix f x ≠ 0 := fun h => z (mix_vanish pf i x h)
    unfold thermal entropy
    rw [Real.log_div z hr, Real.log_div z hg,Real.log_div hg hr]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_univ,Turn,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,angularMix,entropy,thermal]
  ring

variable {U : Set Space} {T b m : ℝ} {β : ℝ → ℝ} {f : PhasePoint → ℝ}

/-- Each summand evaluates the old density at one rotated velocity. The
two signs are equally weighted, including for a variable angular rate. -/
def angularSample (β : ℝ → ℝ) (f : PhasePoint → ℝ) (k : Turn) : PhasePoint → ℝ :=
  f ∘ turnPhase β k

/-- Gas update by averaging at the six rotated velocities. -/
def angularGas (β : ℝ → ℝ) (f : PhasePoint → ℝ) : PhasePoint → ℝ :=
  angularMix (angularSample β f)

/-- Energy units of entropy dissipated in the angular kernel. -/
def angularLoss (β : ℝ → ℝ) (U : Set Space) (T : ℝ) (f : PhasePoint → ℝ) : ℝ :=
  T * (∑ i, ∫ x in launch U, entropy (angularSample β f i x)
    (angularGas β f x) ∂phaseVolume) / 6

theorem angularLoss_nonneg (p : 0 < T) (hf : FiniteGas U T b m f) (β : ℝ → ℝ) :
    0 ≤ angularLoss β U T f := by
  have pf : ∀ i x, 0 ≤ angularSample β f i x := fun _ _ => hf.nonneg _
  exact div_nonneg (mul_nonneg p.le (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => (angularKL_bounds pf i x).1)) (by norm_num)

theorem angularSample_mass (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f)
    (i : Turn) : IntegrableOn (angularSample β f i) (launch U) phaseVolume :=
  ((turnPhase_preserves op h i).integrable_comp hf.mass.aestronglyMeasurable).mpr hf.mass

private theorem turn_cost (T b m : ℝ) (β : ℝ → ℝ) (i : Turn) (f : PhasePoint → ℝ)
    (x : PhasePoint) :
    thermal T b m (angularSample β f i x) x.2 =
    thermal T b m (f (turnPhase β i x)) (turnPhase β i x).2 := by
  simp only [angularSample,Function.comp_apply,turnPhase,radialTurn,
    thermal,thermalRef,kinetic,turn_norm_sq]

theorem angularSample_cost (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f)
    (i : Turn) : IntegrableOn (fun x => thermal T b m (angularSample β f i x) x.2)
      (launch U) phaseVolume := by
  simp_rw [turn_cost]
  exact ((turnPhase_preserves op h i).integrable_comp
    hf.cost.aestronglyMeasurable).mpr hf.cost

theorem angularGas_data (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f) :
    FiniteGas U T b m (angularGas β f) := by
  have pf : ∀ i x, 0 ≤ angularSample β f i x := fun _ _ => hf.nonneg _
  have a := angularSample_mass op h hf
  refine ⟨hf.reference, fun x => div_nonneg (Finset.sum_nonneg fun i _ => pf i x)
    (by norm_num), (integrable_finsetSum _ (fun i _ => a i)).div_const _,?_⟩
  unfold angularGas
  simp_rw [fun x : PhasePoint => thermal_gap pf hf.reference T m x.2 x]
  exact ((integrable_finsetSum _ (fun i _ => angularSample_cost op h hf i)).sub
    ((integrable_finsetSum _ (fun i _ => angularKL_integrable pf a i)).const_mul T)).div_const 6

/-- The identity keeps the exact entropy production of the rotations. -/
theorem angularGas_free (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f) :
    free T b m U (angularGas β f) + angularLoss β U T f = free T b m U f := by
  have pf : ∀ i x, 0 ≤ angularSample β f i x := fun _ _ => hf.nonneg _
  have c := angularSample_cost op h hf
  have a := angularKL_integrable pf (angularSample_mass op h hf)
  have e (i : Turn) : (∫ x in launch U, thermal T b m
      (angularSample β f i x) x.2 ∂phaseVolume) = free T b m U f := by
    simp_rw [turn_cost]
    exact turnPhase_integral op h i hf.cost
  unfold free angularGas
  simp_rw [fun x : PhasePoint => thermal_gap pf hf.reference T m x.2 x]
  rw [integral_div, integral_sub (integrable_finsetSum _ (fun i _ => c i))
    ((integrable_finsetSum _ (fun i _ => a i)).const_mul T),
    integral_const_mul, integral_finsetSum _ (fun i _ => c i),
    integral_finsetSum _ (fun i _ => a i)]
  simp_rw [e]
  simp [Turn,angularLoss,angularGas,free]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
