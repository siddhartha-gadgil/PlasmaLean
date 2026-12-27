/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnSpread

/-! # Daughter moments in the retained launch law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff


open PlasmaLean.Circular.Construction.Flow.Persist.Burn
variable {d t T a n : ℝ} {k : ℝ → ℝ}

abbrev PairV := Space × Space
abbrev pairLaw := standard.prod standard
def relE (d t T : ℝ) (p : PairV) := relative d t (physicalPair d t T p)
def comE (d t T : ℝ) (p : PairV) := center d t (physicalPair d t T p)

theorem full_factor (hd : 0 < d) (ht : 0 < t) (pt : 0 < T) (g h : ℝ → ℝ) :
    (∫ p, g (relE d t T p) * h (comE d t T p) ∂pairLaw) =
      average T g * average T h :=
  (physical_integral hd ht pt (fun p => g (relative d t p) * h (center d t p))).trans
    (factor hd ht pt g h)

private theorem full_kin (pt : 0 < T) :
    Integrable (energyAt T) standard ∧ Integrable (fun x => energyAt T x ^ 2) standard := by
  constructor
  · by_contra h
    have y := energy_mean T
    rw [integral_undef h] at y
    linarith
  · by_contra h
    have y := energy_second T
    rw [integral_undef h] at y
    nlinarith [sq_pos_of_pos pt]

theorem com_center (pt : 0 < T) :
    average T (fun x => x-3*T/2) = 0 ∧
    average T (fun x => (x-3*T/2)^2) = 1.5*T^2 := by
  obtain ⟨i,j⟩ := full_kin pt
  constructor
  · rw [← energy_law T (fun x => x-3*T/2),integral_sub i (integrable_const _),
      integral_const,probReal_univ,one_smul,energy_mean,sub_self]
  · rw [← energy_law T (fun x => (x-3*T/2)^2)]
    simp_rw [sub_sq]
    erw [integral_add (j.sub ((i.const_mul 2).mul_const _)) (integrable_const _),
      integral_sub j ((i.const_mul 2).mul_const _),integral_mul_const,integral_const_mul,
      energy_second,energy_mean,integral_const,probReal_univ,one_smul]
    ring

/-- Elementary uncut moment table, with the mixed moment about 48 keV
vanishing by independence of the two energies. -/
structure EnergyTable {X : Type} [MeasurableSpace X] (ρ : Measure X)
    (w E K : X → ℝ) (T m : ℝ) : Prop where
  norm : (∫ z, w z ∂ρ) = m
  rel : Integrable (fun z => w z * E z) ρ
  center : Integrable (fun z => w z * K z) ρ
  first : (∫ z, w z * E z ∂ρ) ≤ m*48.5
  second : (∫ z, w z * K z ∂ρ) = m*(3*T/2)
  re : Integrable (fun z => w z * (E z-48)^2) ρ
  ce : Integrable (fun z => w z * (K z-3*T/2)^2) ρ
  mix : Integrable (fun z => w z * (E z-48) * (K z-3*T/2)) ρ
  rv : (∫ z, w z * (E z-48)^2 ∂ρ) ≤ m*42^2
  cv : (∫ z, w z * (K z-3*T/2)^2 ∂ρ) = m*(1.5*T^2)
  mixed : (∫ z, w z * (E z-48) * (K z-3*T/2) ∂ρ) = 0

theorem energy_table (hd : 0 < d) (ht : 0 < t) (pt : 0 < T)
    (ck : Continuous k) (bk : ∀ E, k E ∈ Icc 0 16.9)
    (off : ∀ E, E ∉ Ioo 8 90 → k E = 0)
    (h : average T (fun x => k x*x) ≤ average T k*48.5) :
    EnergyTable pairLaw (fun p => k (relE d t T p)) (relE d t T) (comE d t T) T
      (average T k) := by
  let E := relE d t T
  let K := comE d t T
  let w := fun p => k (E p)
  have e : Continuous E := by unfold E relE relative; fun_prop
  have l : Continuous K := by unfold K comE center; fun_prop
  have cw : Continuous w := ck.comp e
  have s (z) (nz : w z ≠ 0) : E z ∈ Ioo 8 90 := not_not.mp fun b => nz (off _ b)
  have iw : Integrable w pairLaw :=
    .of_bound cw.measurable.aestronglyMeasurable 16.9 (ae_of_all _ fun z => by
      unfold w; rw [Real.norm_eq_abs,abs_of_nonneg (bk _).1]; exact (bk _).2)
  have m : (∫ z, w z ∂pairLaw) = average T k :=
    (physical_integral hd ht pt (fun p => k (relative d t p))).trans (relative_average hd ht pt k)
  have j : Integrable K pairLaw := by
    by_contra hj
    have r := full_factor hd ht pt (fun _ => 1) id
    simp only [average,id_eq,one_mul,mul_one,gamma_mass,mean_energy] at r
    rw [integral_undef hj] at r
    linarith
  have r : Integrable (fun z => (K z-3*T/2)^2) pairLaw := by
    by_contra hj
    have r := full_factor hd ht pt (fun _ => 1) (fun x => (x-3*T/2)^2)
    rw [(com_center pt).2] at r
    simp only [average,one_mul,mul_one,gamma_mass] at r
    rw [integral_undef hj] at r
    nlinarith [sq_pos_of_pos pt]
  have bw : ∀ᵐ z ∂pairLaw, ‖w z‖ ≤ 16.9 :=
    ae_of_all _ fun z => by unfold w; rw [Real.norm_eq_abs,abs_of_nonneg (bk _).1]; exact (bk _).2
  have b (z) : w z*(E z-48)^2 ≤ w z*42^2 := by
    by_cases nz : w z = 0
    · simp [nz]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by norm_num; rw [abs_le]; constructor <;>
      linarith [(s z nz).1,(s z nz).2])) (bk _).1
  have re : Integrable (fun z => w z*(E z-48)^2) pairLaw :=
    (iw.mul_const _).mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bk _).1 (sq_nonneg _))]
      exact b z)
  refine ⟨m,?_,j.bdd_mul cw.measurable.aestronglyMeasurable bw,?_,?_,re,
    r.bdd_mul cw.measurable.aestronglyMeasurable bw,?_,?_,?_,?_⟩
  · change Integrable (fun z => w z*E z) _
    refine .of_bound (by fun_prop) (16.9*90) (ae_of_all _ fun z => ?_)
    by_cases nz : w z = 0
    · rw [nz,zero_mul,norm_zero]; norm_num
    have u : w z ∈ Icc 0 16.9 := bk _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg u.1 (by linarith [(s z nz).1]))]
    exact mul_le_mul u.2 (s z nz).2.le (by linarith [(s z nz).1]) (by norm_num)
  · exact le_trans ((physical_integral hd ht pt
      (fun p => k (relative d t p)*relative d t p)).trans
        (relative_average hd ht pt (fun x => k x*x))).le h
  · exact (full_factor hd ht pt k id).trans (by rw [show average T id = 3*T/2 from mean_energy T])
  · change Integrable (fun z => w z*(E z-48)*(K z-3*T/2)) _
    apply (j.sub (integrable_const (3*T/2))).bdd_mul (by fun_prop) (c:=16.9*42)
    filter_upwards with z
    by_cases nz : w z = 0
    · rw [nz,zero_mul,norm_zero]; norm_num
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (bk _).1]
    exact mul_le_mul (bk _).2 (by rw [abs_le]; constructor <;>
      linarith [(s z nz).1,(s z nz).2]) (abs_nonneg _) (by norm_num)
  · exact (integral_mono re (iw.mul_const _) b).trans_eq (by rw [integral_mul_const,m])
  · rw [full_factor hd ht pt k (fun x => (x-3*T/2)^2),(com_center pt).2]
  · rw [full_factor hd ht pt (fun x => k x*(x-48)) (fun x => x-3*T/2),
      (com_center pt).1,mul_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
