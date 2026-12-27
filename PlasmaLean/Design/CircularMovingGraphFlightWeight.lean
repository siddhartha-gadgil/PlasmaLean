/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightCompact
public import PlasmaLean.Design.CircularMovingGraphFlightCutoff

/-! # Maxwellian number and initial energy retention with repeated scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation

namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical




variable {X : Run} {B : Space → Space} {U K W S : Set Space} {a h k R V v p L : ℝ}



open Liouville Lorentz
open scoped ENNReal

private theorem weighted {μ : Measure Phase} {A E : Set Phase} {δ : ℝ}
    (ma : MeasurableSet A) (fin : μ A ≠ ⊤) (pd : 0 < δ)
    (bad : μ.real (A ∩ E) < δ/2 * μ.real A)
    {f : Phase → ℝ} (one : ∀ y, f y ≤ 1) (good : ∀ y ∉ E, f y ≤ δ/2) :
    (∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) < ENNReal.ofReal δ * μ A := by
  have bd : μ (A ∩ E) ≠ ⊤ := ne_top_of_le_ne_top fin (measure_mono inter_subset_left)
  have half := half_pos pd
  have less : μ (A ∩ E) < ENNReal.ofReal (δ/2) * μ A := by
    have p := ENNReal.ofReal_lt_ofReal_iff (mul_pos half
      (lt_of_le_of_lt measureReal_nonneg bad |> fun h => pos_of_mul_pos_right h half.le)) |>.mpr bad
    rwa [ENNReal.ofReal_mul half.le,Measure.real,Measure.real,ENNReal.ofReal_toReal fin,
      ENNReal.ofReal_toReal bd] at p
  calc
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (δ/2) + E.indicator (fun _ => (1:ℝ≥0∞)) y ∂μ := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases m : y ∈ E
      · rw [indicator_of_mem m]
        exact (ENNReal.ofReal_le_one.mpr (one y)).trans (le_add_self)
      · rw [indicator_of_notMem m,add_zero]
        exact ENNReal.ofReal_le_ofReal (good y m)
    _ ≤ ENNReal.ofReal (δ/2) * μ A + μ (A ∩ E) := by
      rw [lintegral_add_left measurable_const,setLIntegral_const]
      apply add_le_add le_rfl
      have h := lintegral_indicator_const_le (μ := μ.restrict A) E 1
      rwa [one_mul,Measure.restrict_apply' ma,inter_comm] at h
    _ < _ := by
      have a := ENNReal.add_lt_add_left
        (show ENNReal.ofReal (δ/2) * μ A ≠ ⊤ from ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) less
      rwa [← add_mul,← ENNReal.ofReal_add half.le half.le,add_halves] at a


/-- Reference-coordinate Maxwellian launches. The velocity norm is unchanged
by the spatial dilation. A common measurable upper envelope covers every
allowed choice of scattering axes, even adaptive ones. -/
def Retention (X : Run) (U : Set Space) (β h L T δ : ℝ) :=
  let A := position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)
  ∃ f : Phase → ℝ, Measurable f ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
    (∀ y, ∀ n : ℕ, n*h ≤ T → ∀ p,
      Risk X ((fun x => L • x) '' U) ‖(WithLp.toLp 2 (velocity y) : Space)‖ h n
        (L • (WithLp.toLp 2 (position y) : Space)) p → p ≤ f y) ∧
    ∀ en : Bool, let μ := ensemble (Liouville.weight β en)
      μ A ≠ ⊤ ∧ 0 < μ.real A ∧
        (∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) < ENNReal.ofReal δ * μ A

theorem retention (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (op : IsOpen U) (uk : U ⊆ K) (ne : U.Nonempty)
    (a : ℝ) (ph : 0 < h) {β δ : ℝ} (pb : 0 < β) (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ X, Physical X (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) a →
      Retention X U β h L (c*L^2) δ := by
  obtain ⟨S,cs,su,V,pv,cut⟩ := flight_cutoff op (cp.isBounded.subset uk) ne pb (half_pos pd)
  obtain ⟨c,pc,ev⟩ := compact_risk vac cp sub op uk cs su a ph pv (half_pos pd)
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let A := position ⁻¹' (e ⁻¹' U)
  let E := {x | e (position x) ∉ S ∨ V < ‖e (velocity x)‖}
  have cx : Continuous position := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> exact continuous_apply _
  have cv : Continuous velocity := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> exact continuous_apply _
  have ma : MeasurableSet A := (op.preimage (e.continuous.comp cx)).measurableSet
  have me : MeasurableSet E := ((cs.isClosed.isOpen_compl.preimage (e.continuous.comp cx)).union
    (isOpen_lt continuous_const (e.continuous.comp cv).norm)).measurableSet
  let f := E.piecewise (fun _ => (1:ℝ)) (fun _ => min 1 (δ/2))
  have bound (y) : f y ∈ Icc (0:ℝ) 1 := by
    unfold f piecewise
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨le_min zero_le_one (half_pos pd).le,min_le_left _ _⟩
  refine ⟨c,pc,?_⟩
  filter_upwards [ev] with L hL
  refine ⟨hL.1,?_⟩
  intro X phys
  unfold Retention
  intro A'
  refine ⟨f,measurable_const.piecewise me measurable_const,bound,?_,?_⟩
  · intro y n hn p risk
    by_cases m : y ∈ E
    · simp only [f,piecewise,m,ite_true]
      exact risk.probability.2
    simp only [f,piecewise,m,ite_false]
    have g : e (position y) ∈ S ∧ ‖e (velocity y)‖ ≤ V := by simpa [E,not_or] using m
    exact le_min risk.probability.2 (hL.2 X phys n hn _ g.1 _ g.2 _ risk)
  · intro en μ
    obtain ⟨fin,pos,bad⟩ := cut en
    refine ⟨fin,pos,weighted (E := E) ma fin pd bad (fun y => (bound y).2) ?_⟩
    intro y hy
    simp [f,hy]

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
