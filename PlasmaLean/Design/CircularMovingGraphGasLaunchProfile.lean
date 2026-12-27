/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasLaunchGaussian
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite entropy launch on measurable pressure cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Maxwellian phase density with the given number density profile. -/
def cellGas (T m : ℝ) (ρ : Space → ℝ) (x : PhasePoint) :=
  ρ x.1 * gasMax (m/(2*T)) x.2

variable {T b m C : ℝ} {U : Set Space} {ρ : Space → ℝ}

theorem cellGas_thermal (pt : 0 < T) (pm : 0 < m) (pb : 0 < b)
    (p : ∀ x, 0 ≤ ρ x) (x : PhasePoint) :
    thermal T b m (cellGas T m ρ x) x.2 =
    T * (ρ x.1 * Real.log (ρ x.1) - ρ x.1 * (Real.log (gasZ (m/(2*T))*b) + 1))
      * gasMax (m/(2*T)) x.2 := by
  let β := m/(2*T)
  have pp : 0 < β := by unfold β; positivity
  have v := gasMax_pos pp x.2
  have q := gasZ_pos pp
  unfold cellGas
  rw [thermal_eq pt pb m (mul_nonneg (p x.1) v.le)]
  change _ = T * (_ - _ * (Real.log (gasZ β*b)+1))*gasMax β x.2
  rcases (p x.1).eq_or_lt with e|r
  · simp [← e]
  change T*(ρ x.1 * gasMax β x.2 * Real.log (ρ x.1 * gasMax β x.2/b)
    - ρ x.1 * gasMax β x.2)+ρ x.1 * gasMax β x.2 * kinetic m x.2 = _
  rw [Real.log_div (by positivity) pb.ne',Real.log_mul r.ne' v.ne',
    Real.log_mul q.ne' pb.ne', show Real.log (gasMax β x.2) =
      -β*‖x.2‖^2 - Real.log (gasZ β) by
        rw [gasMax,Real.log_div (Real.exp_pos _).ne' q.ne',Real.log_exp]]
  unfold kinetic β
  field_simp
  ring


theorem gas_domain (U : Set Space) :
    phaseVolume.restrict (launch U) =
    (volume.restrict U).prod (volume : Measure Space) := by
  rw [show launch U = U ×ˢ (univ : Set Space) by ext; simp [launch]]
  unfold phaseVolume
  rw [← Measure.prod_restrict,Measure.restrict_univ]

private theorem profile_comp {g : ℝ → ℝ} (cg : Continuous g)
    (mu : MeasurableSet U) (fin : volume U ≠ ∞)
    (mr : AEStronglyMeasurable ρ (volume.restrict U))
    (bd : ∀ x ∈ U, ρ x ∈ Icc 0 C) : IntegrableOn (g ∘ ρ) U := by
  obtain ⟨K,b⟩ := (isCompact_Icc (a := 0) (b := C)).exists_bound_of_continuousOn cg.continuousOn
  refine (integrableOn_const (C := K) fin).mono' (cg.comp_aestronglyMeasurable mr) ?_
  filter_upwards [ae_restrict_mem mu] with x hx
  exact b _ (bd x hx)

theorem cellGas_finite (pt : 0 < T) (pm : 0 < m) (pb : 0 < b)
    (mu : MeasurableSet U) (fin : volume U ≠ ∞)
    (mr : AEStronglyMeasurable ρ (volume.restrict U))
    (p : ∀ x, 0 ≤ ρ x) (bd : ∀ x ∈ U, ρ x ≤ C) :
    FiniteGas U T b m (cellGas T m ρ) := by
  have bound : ∀ x ∈ U, ρ x ∈ Icc 0 C := fun x hx => ⟨p x, bd x hx⟩
  have i := gasMax_int (show 0 < m/(2*T) by positivity)
  refine ⟨pb,fun x => mul_nonneg (p x.1) (gasMax_pos (by positivity) x.2).le,?_,?_⟩
  · rw [IntegrableOn,gas_domain]
    exact (profile_comp continuous_id mu fin mr bound).mul_prod i
  rw [IntegrableOn,gas_domain]
  simp_rw [cellGas_thermal pt pm pb p]
  exact (profile_comp (g := fun y => T*(y*Real.log y-y*(Real.log (gasZ (m/(2*T))*b)+1)))
    (continuous_const.mul (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)))
    mu fin mr bound).mul_prod i

/-- The launch has the prescribed number density at every point. -/
theorem cellGas_number (pt : 0 < T) (pm : 0 < m) (ρ : Space → ℝ) (x : Space) :
    ∫ v, cellGas T m ρ (x,v) = ρ x := by
  simp only [cellGas,integral_const_mul,gasMax_mass (show 0 < m/(2*T) by positivity),mul_one]

theorem cellGas_mass (pt : 0 < T) (pm : 0 < m) (ρ : Space → ℝ) (U : Set Space) :
    gasMass U (cellGas T m ρ) = ∫ x in U, ρ x := by
  rw [gasMass,gas_domain]
  unfold cellGas
  rw [integral_prod_mul ρ (gasMax (m/(2*T))),gasMax_mass (by positivity),mul_one]

/-- Thermal kinetic energy density in units with Boltzmann constant one. -/
theorem cellGas_energy (pt : 0 < T) (pm : 0 < m) (ρ : Space → ℝ) (x : Space) :
    (∫ v, kinetic m v * cellGas T m ρ (x,v)) = 3/2*T*ρ x := by
  have e (v : Space) : kinetic m v * cellGas T m ρ (x,v) =
      (m/2*ρ x) * (‖v‖^2*gasMax (m/(2*T)) v) := by unfold kinetic cellGas; ring
  simp_rw [e]
  rw [integral_const_mul,gasMax_energy (by positivity)]
  field_simp

/-- The stress pairing is exactly the pressure times the Euclidean metric. -/
theorem cellGas_tensor (pt : 0 < T) (pm : 0 < m) (ρ : Space → ℝ) (x a d : Space) :
    (∫ v, m * ⟪a,v⟫ * ⟪d,v⟫ * cellGas T m ρ (x,v)) = T*ρ x*⟪a,d⟫ := by
  have e (v : Space) : m * ⟪a,v⟫ * ⟪d,v⟫ * cellGas T m ρ (x,v) =
      (m*ρ x) * (⟪a,v⟫ * ⟪d,v⟫ * gasMax (m/(2*T)) v) := by unfold cellGas; ring
  simp_rw [e]
  rw [integral_const_mul,gasMax_tensor (by positivity)]
  field_simp

/-- The launch has zero mean velocity, with absolute integrability. -/
theorem cellGas_momentum (pt : 0 < T) (pm : 0 < m) (ρ : Space → ℝ) (x : Space) :
    Integrable (fun v => cellGas T m ρ (x,v) • v) ∧
    (∫ v, cellGas T m ρ (x,v) • v) = (0 : Space) := by
  have p : 0 < m/(2*T) := by positivity
  let g := fun v => cellGas T m ρ (x,v) • v
  have i : Integrable g := by
    have c : Continuous g := by simp only [g,cellGas,gasMax]; fun_prop
    refine (((gasMax_int p).add (gasMax_second p)).const_mul |ρ x|).mono'
      c.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    simp only [g,cellGas,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (gasMax_pos p v),
      Pi.add_apply,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right
      (show ‖v‖ ≤ 1 + ‖v‖^2 by nlinarith [sq_nonneg (‖v‖-1)]) (gasMax_pos p v).le]
  refine ⟨i,?_⟩
  have e : (∫ v, g (-v)) = ∫ v, g v := integral_neg_eq_self g volume
  have odd (v : Space) : g (-v) = -g v := by simp [g,cellGas,gasMax]
  simp_rw [odd,integral_neg] at e
  have z : (2:ℝ) • (∫ a, g a) = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
