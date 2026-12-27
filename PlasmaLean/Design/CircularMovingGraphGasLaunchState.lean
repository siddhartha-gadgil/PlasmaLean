/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasLaunchProfile
import Mathlib.MeasureTheory.Integral.Prod

/-! # Neutral multispecies Maxwellian launch on pressure cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {T b m C : ℝ} {U : Set Space} {ρ : Space → ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ψ : Space → V} {R : ℝ}

/-- Each species' modal moment is the spatial integral of its number
density times the charge-weighted test. -/
theorem cellGas_charge (pt : 0 < T) (pm : 0 < m) (op : IsOpen U)
    (s : Continuous ψ) (bd : ∀ x ∈ U, ‖ψ x‖ ≤ R) (q : ℝ)
    (hf : FiniteGas U T b m (cellGas T m ρ)) :
    chargeMoment ψ U q (cellGas T m ρ) = ∫ x in U, ρ x • (q • ψ x) := by
  have i := charge_integrable op s bd q hf.mass
  rw [IntegrableOn,gas_domain] at i
  rw [chargeMoment,gas_domain,integral_prod _ i]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [integral_smul_const,cellGas_number pt pm]

variable {ι : Type} [Fintype ι] {M Q b₀ : ι → ℝ}
    {n : ι → Space → ℝ}

/-- Launch densities can jump across cells and vanish on vacuum cells.
The number profiles need only be measurable on the launch domain. -/
def gasLaunch (pt : 0 < T) (pm : ∀ i, 0 < M i) (pb : ∀ i, 0 < b₀ i)
    (mu : MeasurableSet U) (fin : volume U ≠ ∞)
    (mn : ∀ i, AEStronglyMeasurable (n i) (volume.restrict U))
    (pn : ∀ i x, 0 ≤ n i x) (bd : ∀ i x, x ∈ U → n i x ≤ C) :
    GasState U T b₀ M :=
  ⟨fun i => cellGas T (M i) (n i),
    fun i => cellGas_finite pt (pm i) (pb i) mu fin (mn i) (pn i) (bd i)⟩

/-- Charge neutrality a.e. suffices for exactly zero initial modal field. -/
theorem gasLaunch_neutral (pt : 0 < T) (pm : ∀ i, 0 < M i) (pb : ∀ i, 0 < b₀ i)
    (op : IsOpen U) (fin : volume U ≠ ∞)
    (mn : ∀ i, AEStronglyMeasurable (n i) (volume.restrict U))
    (pn : ∀ i x, 0 ≤ n i x) (bd : ∀ i x, x ∈ U → n i x ≤ C)
    (s : Continuous ψ) (test : ∀ x ∈ U, ‖ψ x‖ ≤ R)
    (zero : ∀ᵐ x ∂volume.restrict U, ∑ i, Q i * n i x = 0) :
    totalMoment ψ U Q (gasLaunch pt pm pb op.measurableSet fin mn pn bd).val = 0 := by
  have i (j : ι) : IntegrableOn (fun x => n j x • (Q j • ψ x)) U := by
    have c : Continuous (fun x => Q j • ψ x) := continuous_const.smul s
    refine (integrableOn_const (C := C*(‖Q j‖*R)) fin).mono'
      ((mn j).smul c.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem op.measurableSet] with x hx
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pn j x)]
    exact mul_le_mul (bd j x hx)
      (mul_le_mul_of_nonneg_left (test x hx) (norm_nonneg _))
      (by positivity) ((pn j x).trans (bd j x hx))
  have e (j : ι) := cellGas_charge pt (pm j) op s test (Q j)
    (cellGas_finite pt (pm j) (pb j) op.measurableSet fin (mn j) (pn j) (bd j))
  simp only [totalMoment,gasLaunch,e]
  rw [← integral_finsetSum _ (fun j _ => i j)]
  apply integral_eq_zero_of_ae
  filter_upwards [zero] with x hx
  simp_rw [smul_smul, mul_comm (n _ x)]
  rw [← Finset.sum_smul,hx,zero_smul]
  rfl

/-- The common-temperature mixture has isotropic stress T times its
total number density, with no smoothness assumption on the cells. -/
theorem gasLaunch_pressure (pt : 0 < T) (pm : ∀ i, 0 < M i) (n : ι → Space → ℝ)
    (x a d : Space) :
    (∑ i, ∫ v, M i * ⟪a,v⟫ * ⟪d,v⟫ * cellGas T (M i) (n i) (x,v)) =
      T*(∑ i, n i x)*⟪a,d⟫ := by
  simp_rw [fun i => cellGas_tensor pt (pm i) (n i) x a d]
  rw [← Finset.sum_mul,← Finset.mul_sum]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
