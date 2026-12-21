/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalBand
public import PlasmaLean.Design.CircularAmplitude
public import PlasmaLean.Theory.Circular.AmplitudeBand
public import PlasmaLean.Theory.Circular.ThermalScale

/-! # Thermal confinement at fixed charge as the field amplitude increases -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- The scaled physical population has the same positions, parallel
velocities and energies. Its moment and pitch are divided by L. -/
def ScaledBand (p : Poly) (L m q T r t : ℝ) (S V : Set GCBirth) (E I : Set ℝ) (f : ℝ) : Prop :=
  GuidingCentreBand (L • target p) m q mirrorAxis (thermalMeasure (L • target p) m T)
    (rescaleBirth L '' S) (rescaleBirth L '' V) E ((fun x => x/L) '' I) f r t ∧
    ∀ b ∈ rescaleBirth L '' V, ∀ u ∈ Icc 0 t, ∀ z,
      GCBirthOrbitOn (L • target p) m q b z u → (z u).1 ∈ domain

/-- The lower bound on duration grows quadratically with field amplitude. -/
theorem InverseBand.amplitude {m μ q T r : ℝ} {S : Set GCBirth} {E I : Set ℝ}
    (h : InverseBand p θ μ m r (thermalMeasure (target p) m T) S E I)
    (hq : q ≠ 0) :
    ∃ C ρ f : ℝ, 0 < C ∧ 0 < ρ ∧ 0 < f ∧
      ∀ᶠ L : ℝ in atTop, ScaledBand p L m q T r (C*L^2) S
        (Metric.ball (mirrorCenter θ μ) ρ) E I f := by
  obtain ⟨C,η,ρ,hC,hη,hρ,fp,all⟩ := h
  refine ⟨C*q^2,ρ,_,mul_pos hC (sq_pos_of_ne_zero hq),hρ,fp,?_⟩
  have t : Tendsto (fun L : ℝ => (L*q)⁻¹) atTop (𝓝 0) := by
    simp_rw [mul_inv_rev]
    simpa using (tendsto_const_nhds (x := q⁻¹)).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ),t.abs.eventually
    (gt_mem_nhds (by simpa using hη))] with L hL small
  have b := all _ (inv_ne_zero (mul_ne_zero hL.ne' hq)) small
  rw [inv_inv,show C/((L*q)⁻¹)^2 = C*q^2*L^2 by rw [inv_pow,div_inv_eq_mul]; ring] at b
  have a := b.1.rescale hL
  rw [thermalMeasure_rescale hL] at a
  refine ⟨a,?_⟩
  rintro _ ⟨y,hy,rfl⟩ s hs z hz
  exact b.2 y hy s hs z ((amplitude_orbit (target p) hL m q y.2.2 y.1 y.2.1 z s).mp hz)

/-- A specified finite duration can be reached by taking a sufficiently
large field amplitude. The covered share stays fixed as duration increases. -/
theorem InverseBand.duration {m μ q T r : ℝ} {S : Set GCBirth} {E I : Set ℝ}
    (h : InverseBand p θ μ m r (thermalMeasure (target p) m T) S E I)
    (hq : q ≠ 0) :
    ∃ ρ f : ℝ, 0 < ρ ∧ 0 < f ∧ ∀ t : ℝ, 0 < t →
      ∀ᶠ L : ℝ in atTop, ScaledBand p L m q T r t S
        (Metric.ball (mirrorCenter θ μ) ρ) E I f := by
  obtain ⟨C,ρ,f,cp,rp,fp,ev⟩ := h.amplitude hq
  refine ⟨ρ,f,rp,fp,?_⟩
  intro t tp
  filter_upwards [ev,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (t/C)] with L b one lt
  have le : t ≤ C*L^2 := by
    have d := (div_le_iff₀ cp).mp lt
    nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) cp.le]
  exact ⟨b.1.shorten tp le,fun y hy u hu => b.2 y hy u (Icc_subset_Icc_right le hu)⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
