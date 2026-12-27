/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasLaunchState

/-! # Maxwellian initialization from a prescribed pressure profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {T C : ℝ} {U : Set Space} {p : Space → ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ψ : Space → V} {R : ℝ}
  {ι : Type} [Fintype ι] {M Q b₀ r : ι → ℝ}

/-- Species fractions r share one temperature and pressure profile. Values
outside the domain are immaterial and set to zero. -/
def partialNumber (T : ℝ) (U : Set Space) (p : Space → ℝ) (r : ι → ℝ)
    (i : ι) (x : Space) := r i * (U.indicator p x / T)

/-- A bounded, nonnegative pressure on U gives a finite gas with precisely
that pressure. Cell interfaces require no continuity. -/
theorem pressure_launch (pt : 0 < T) (pm : ∀ i, 0 < M i) (pb : ∀ i, 0 < b₀ i)
    (op : IsOpen U) (fin : volume U ≠ ∞)
    (hp : AEStronglyMeasurable p (volume.restrict U))
    (pp : ∀ x ∈ U, 0 ≤ p x) (bd : ∀ x ∈ U, p x ≤ C)
    (pr : ∀ i, 0 ≤ r i) (total : ∑ i, r i = 1) (neutral : ∑ i, Q i * r i = 0)
    (s : Continuous ψ) (test : ∀ x ∈ U, ‖ψ x‖ ≤ R) :
    ∃ g : GasState U T b₀ M,
      (∀ i, g.val i = cellGas T (M i) (partialNumber T U p r i)) ∧
      totalMoment ψ U Q g.val = 0 ∧
      ∀ x ∈ U, ∀ a d : Space,
        (∑ i, ∫ v, M i * ⟪a,v⟫ * ⟪d,v⟫ * g.val i (x,v)) = p x * ⟪a,d⟫ := by
  let n := partialNumber T U p r
  have mn (i : ι) : AEStronglyMeasurable (n i) (volume.restrict U) :=
    ((hp.indicator op.measurableSet).aemeasurable.div_const T).aestronglyMeasurable.const_mul (r i)
  have pn (i : ι) (x : Space) : 0 ≤ n i x :=
    mul_nonneg (pr i) (div_nonneg (indicator_nonneg pp x) pt.le)
  have b (i : ι) (x : Space) (hx : x ∈ U) : n i x ≤ C/T := by
    unfold n partialNumber
    rw [indicator_of_mem hx]
    have le : r i ≤ 1 := total ▸ Finset.single_le_sum (f := r)
      (fun j _ => pr j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_left (div_nonneg (pp x hx) pt.le) le).trans
      (div_le_div_of_nonneg_right (bd x hx) pt.le)
  have charge : ∀ᵐ x ∂volume.restrict U, ∑ i, Q i * n i x = 0 := by
    apply ae_of_all
    intro x
    simp only [n,partialNumber,← mul_assoc,← Finset.sum_mul,neutral,zero_mul]
  refine ⟨gasLaunch pt pm pb op.measurableSet fin mn pn b,fun _ => rfl,
    gasLaunch_neutral pt pm pb op fin mn pn b s test charge,?_⟩
  intro x hx a d
  refine (gasLaunch_pressure pt pm n x a d).trans ?_
  simp only [n,partialNumber,indicator_of_mem hx,← Finset.sum_mul,total,one_mul,
    mul_div_cancel₀ _ pt.ne']

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
