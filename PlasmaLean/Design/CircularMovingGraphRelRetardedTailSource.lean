/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedField

/-! # Tail of a spatial source at fixed momentum radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Real Metric
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped ENNReal NNReal

variable {q : Fin 6 → ℝ} {T ρ M N P A s : ℝ} {G : ℝ → Cell → Cell}

/-- Spatial density of the total variation in the open high-momentum tail.
The signed source and the phase density use the same convention. -/
def mass (A : ℝ) (g : Total) (x : Space) : ℝ :=
  ∫ y in (allSlots A)ᶜ, |g (x,y)| ∂Species.μ

theorem mass_nonneg (A : ℝ) (g : Total) (x : Space) : 0 ≤ mass A g x :=
  integral_nonneg fun _ => abs_nonneg _

theorem mass_meas (A : ℝ) (g : Total) : Measurable (mass A g) := by
  have h : StronglyMeasurable (Function.uncurry (fun x y => |g (x,y)|)) :=
    by
      change StronglyMeasurable (fun z => |g z|)
      simpa only [Real.norm_eq_abs] using (Lp.stronglyMeasurable g).norm
  exact h.integral_prod_right.measurable

theorem mass_int (A : ℝ) (g : Total) : Integrable (mass A g) := by
  have h := (L1.integrable_coeFn g).abs.integrableOn
    (s := (univ : Set Space) ×ˢ (allSlots A)ᶜ)
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  exact h.integral_prod_left

theorem mass_integral (A : ℝ) (g : Total) :
    (∫ x, mass A g x) = ∫ z in (univ : Set Space) ×ˢ (allSlots A)ᶜ, |g z| ∂Species.ν := by
  have h := (L1.integrable_coeFn g).abs.integrableOn
    (s := (univ : Set Space) ×ˢ (allSlots A)ᶜ)
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  rw [← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ h]
  rfl

theorem mass_le (A : ℝ) (g : Total) : (∫ x, mass A g x) ≤ ‖g‖ := by
  rw [mass_integral,L1.norm_eq_integral_norm]
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (L1.integrable_coeFn g).abs (ae_of_all _ fun _ => abs_nonneg _)

theorem slots_meas (A : ℝ) : MeasurableSet (allSlots A) :=
  MeasurableSet.univ.prod measurableSet_closedBall

def cellMass (A : ℝ) (u : Cell) : ℝ :=
  ∫ y in (allSlots A)ᶜ, |u y| ∂Species.μ

theorem crop_cell (A : ℝ) (u : Cell) :
    ∃ v : Cell, (∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 A → v y = 0) ∧
      ‖u-v‖ = cellMass A u := by
  have m := (Lp.memLp u).indicator (slots_meas A).nullMeasurableSet
  let v := m.toLp _
  have w : ∀ᵐ y ∂Species.μ, v y = (allSlots A).indicator (⇑u) y := m.coeFn_toLp
  refine ⟨v,?_,?_⟩
  · filter_upwards [w] with y e h
    exact e.trans (indicator_of_notMem (show y ∉ allSlots A from fun b => h b.2) _)
  rw [L1.norm_eq_integral_norm,cellMass,← integral_indicator (slots_meas A).compl]
  apply integral_congr_ae
  filter_upwards [w,Lp.coeFn_sub u v] with y e h
  rw [h,Pi.sub_apply,e,Real.norm_eq_abs]
  by_cases b : y ∈ allSlots A <;> simp [b]

theorem cell_mass_sub (A : ℝ) {u v : Cell}
    (h : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 A → v y = 0) :
    cellMass A u ≤ ‖u-v‖ := by
  rw [L1.norm_eq_integral_norm]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := (allSlots A)ᶜ)
    (L1.integrable_coeFn (u-v)).norm (ae_of_all _ fun _ => norm_nonneg _))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (slots_meas A).compl,ae_restrict_of_ae h,
    ae_restrict_of_ae (Lp.coeFn_sub u v)] with y z j e
  rw [e,Pi.sub_apply,j (fun b => z ⟨mem_univ _,b⟩),sub_zero,Real.norm_eq_abs]

theorem source_cell (a : Source q T ρ M N P G) (h : P ≤ A) (hs : s ∈ Icc 0 T) (u : Cell)
    {K : ℝ≥0} (b : LipschitzWith K (G s)) :
    cellMass A (G s u - ρ • u) ≤ (↑K + |ρ|) * cellMass A u := by
  obtain ⟨v,d,j⟩ := crop_cell A u
  have z : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 A → (G s v - ρ • v : Cell) y = 0 := by
    filter_upwards [a.reach s hs A h v d,d,Lp.coeFn_sub (G s v) (ρ • v),Lp.coeFn_smul ρ v]
      with y g f i l hy
    rw [i,Pi.sub_apply,l,Pi.smul_apply,g hy,f hy,smul_zero,sub_self]
  refine (cell_mass_sub A z).trans ?_
  rw [show G s u - ρ • u - (G s v - ρ • v) = G s u - G s v - ρ • (u - v) by
    rw [smul_sub]; abel,← j,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (b.norm_sub_le _ _) ?_)
  rw [norm_smul,Real.norm_eq_abs]

theorem source_mass_lip (a : Source q T ρ M N P G) (h : P ≤ A) (hs : s ∈ Icc 0 T) (f : Total)
    {K : ℝ≥0} (b : LipschitzWith K (G s)) :
    ∀ᵐ x, mass A (a.spatial s f - ρ • f) x ≤ (↑K + |ρ|) * mass A f x := by
  filter_upwards [spatial_slice a s f,RelFiber.curry_ae ENNReal.one_ne_top f] with x l m
  have d : mass A f x = cellMass A (atPoint f x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae m] with y hy
    exact congrArg abs hy.symm
  rw [d]
  refine le_trans (le_of_eq ?_) (source_cell a h hs (atPoint f x) b)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae l] with y hy
  exact congrArg abs hy

theorem source_mass (a : Source q T ρ M N P G) (h : P ≤ A) (hs : s ∈ Icc 0 T) (f : Total) :
    ∀ᵐ x, mass A (a.spatial s f - ρ • f) x ≤ (↑a.K + |ρ|) * mass A f x :=
  source_mass_lip a h hs f (a.lip s)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
