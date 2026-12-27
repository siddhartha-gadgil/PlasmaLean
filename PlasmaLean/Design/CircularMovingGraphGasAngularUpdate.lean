/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasAngularThermal

/-! # A multispecies speed-dependent angular velocity update for GasFlight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped RealInnerProductSpace

variable {U : Set Space} {T b m : ℝ} {β : ℝ → ℝ} {f : PhasePoint → ℝ}

theorem angularGas_mass (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f) :
    gasMass U (angularGas β f) = gasMass U f := by
  have a (i : Turn) : (∫ x in launch U, angularSample β f i x ∂phaseVolume) =
      gasMass U f := turnPhase_integral op h i hf.mass
  unfold gasMass angularGas angularMix
  rw [integral_div,integral_finsetSum _ (fun i _ => angularSample_mass op h hf i)]
  simp_rw [a]
  simp [Turn,gasMass]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ψ : Space → V} {R : ℝ}

theorem angularGas_charge (op : IsOpen U) (h : Measurable β) (hf : FiniteGas U T b m f)
    (s : Continuous ψ) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R) (q : ℝ) :
    chargeMoment ψ U q (angularGas β f) = chargeMoment ψ U q f := by
  have a := charge_integrable op s bd q hf.mass
  have e (i : Turn) : (∫ x in launch U, angularSample β f i x • (q • ψ x.1)
      ∂phaseVolume) = chargeMoment ψ U q f := turnPhase_integral op h i a
  unfold chargeMoment angularGas angularMix
  simp_rw [div_eq_inv_mul,mul_smul,Finset.sum_smul]
  rw [integral_smul,integral_finsetSum _ (fun i _ =>
    charge_integrable op s bd q (angularSample_mass op h hf i))]
  simp_rw [e]
  simp [Turn,chargeMoment,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

variable {ι : Type} [Fintype ι] {b₀ M Q : ι → ℝ}
    {θ : ι → ℝ → ℝ}

/-- This update acts separately on every species at each spatial point.
The angle can be any measurable function of speed, separately by species. -/
def angularState (op : IsOpen U) (h : ∀ i, Measurable (θ i))
    (g : GasState U T b₀ M) : GasState U T b₀ M :=
  ⟨fun i => angularGas (θ i) (g.val i),fun i => angularGas_data op (h i) (g.property i)⟩

theorem angularState_charge (op : IsOpen U) (h : ∀ i, Measurable (θ i))
    (s : Continuous ψ) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R) (g : GasState U T b₀ M) :
    totalMoment ψ U Q (angularState op h g).val = totalMoment ψ U Q g.val :=
  Finset.sum_congr rfl fun i _ => angularGas_charge op (h i) (g.property i) s bd (Q i)

theorem angularState_free (op : IsOpen U) (h : ∀ i, Measurable (θ i))
    (s : Continuous ψ) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R) (g : GasState U T b₀ M) :
    totalFree ψ U T b₀ M Q (angularState op h g).val +
      (∑ i, angularLoss (θ i) U T (g.val i)) = totalFree ψ U T b₀ M Q g.val := by
  unfold totalFree
  rw [angularState_charge op h s bd,add_right_comm,← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ =>
    angularGas_free op (h i) (g.property i))

/-- Exact six-rotation kernel with dissipation equal to its information loss. -/
def angularUpdate (op : IsOpen U) (s : Continuous ψ) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (pt : 0 < T) (b₀ M Q : ι → ℝ) (h : ∀ i, Measurable (θ i)) :
    VelocityUpdate ψ U T b₀ M Q where
  apply := angularState op h
  drop g := ∑ i, angularLoss (θ i) U T (g.val i)
  positive g := Finset.sum_nonneg fun i _ => angularLoss_nonneg pt (g.property i) _
  mass g i := angularGas_mass op (h i) (g.property i)
  charge := angularState_charge op h s bd
  decrease g := (angularState_free op h s bd g).le

/-- The choice of step in N-459, allowing unbounded measurable collision
frequencies. Only measurability is required for the discrete accounting. -/
def pitchUpdate (op : IsOpen U) (s : Continuous ψ) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (pt : 0 < T) (b₀ M Q : ι → ℝ) (ν : ι → ℝ → ℝ)
    (c : ∀ i, Measurable (ν i)) (h : ℝ) : VelocityUpdate ψ U T b₀ M Q :=
  angularUpdate (θ := fun i r => angularStep (ν i r) h) op s bd pt b₀ M Q
    (fun i => by unfold angularStep; fun_prop)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
