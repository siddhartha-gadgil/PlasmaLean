/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadial

/-! # Physical velocity and zero drift of the radial fuel survivors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Physical velocity in units of the speed of light. The input m is the
mass coefficient in the original Gaussian momentum scaling. -/
def velocity (m θ : ℝ) (z : Space) :=
  (Collision.gamma (scaled m θ z))⁻¹ • scaled m θ z

/-- The normalized flow velocity of one set of survivors. -/
def flowVelocity {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (u : ℝ → Space → ℝ) (t : ℝ) :=
  (∫ z, u t z ∂law ht)⁻¹ • ∫ z, u t z • velocity m θ z ∂law ht

/-- The physical speed is strictly below light speed everywhere. -/
theorem velocity_bound (m θ : ℝ) (z : Space) : ‖velocity m θ z‖ < 1 := by
  let w := scaled m θ z
  have p : 0 < Collision.gamma w := zero_lt_one.trans_le (Collision.gamma_ge w)
  have c : ‖w‖ < Collision.gamma w := by
    rw [← sq_lt_sq₀ (norm_nonneg _) p.le,Collision.gamma_sq]
    linarith
  change ‖(Collision.gamma w)⁻¹ • w‖ < 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_lt_iff₀ p,mul_one]
  exact c

/-- Velocity is an odd function of the incident draw. -/
theorem velocity_neg (m θ : ℝ) (z : Space) : velocity m θ (-z) = -velocity m θ z := by
  simp only [velocity,Collision.gamma,scaled,smul_neg,norm_neg]

/-- The velocity diagnostic is exactly half the rest energy times squared
physical speed on the launch support. -/
theorem physical_velocity_sq {m θ : ℝ} {z : Space} (pm : 0 < m)
    (hm : 1875000 < restEnergy m) (pt : 0 < θ) (b : energyAt θ z ≤ 200) :
    fuelV m θ z = restEnergy m*‖velocity m θ z‖^2/2 := by
  rw [fuelV_eq pm hm pt b,← scaled_energy pm pt z,Collision.x,velocity,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  ring

variable {θ : ℝ} {u v : ℝ → Space → ℝ} {t : ℝ}

/-- The odd, survivor-weighted integrand has vanishing vector integral,
with integrability justified independently of the symmetry argument. -/
theorem zero_velocity (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1)
    (even : ∀ z, u t (-z) = u t z) :
    Integrable (fun z => u t z • velocity m θ z) (law ht) ∧
    (∫ z, u t z • velocity m θ z ∂law ht) = 0 ∧ flowVelocity ht m u t = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  let f := fun z => u t z • velocity m θ z
  have i : Integrable f (law ht) := by
    have w : Measurable (velocity m θ) := by unfold velocity Collision.gamma scaled; fun_prop
    refine .of_bound (me.smul w).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b z).2).trans (velocity_bound m θ z).le
  have q := (law_rotate e ht).integral_comp e.toHomeomorph.measurableEmbedding f
  have a (z) : f (e z) = -f z := by
    change u t (-z) • velocity m θ (-z) = _
    rw [even,velocity_neg,smul_neg]
  simp only [a,integral_neg] at q
  have y : (2:ℝ) • (∫ z, f z ∂law ht) = 0 := by
    rw [two_smul,← neg_add_cancel (∫ z, f z ∂law ht)]
    exact congrArg (· + _) q.symm
  have h := (smul_eq_zero.mp y).resolve_left (by norm_num)
  exact ⟨i,h,by unfold flowVelocity; change _ • (∫ z, f z ∂law ht) = _; rw [h,smul_zero]⟩

/-- The common physical pulse has zero bulk velocity for each fuel separately. -/
theorem survivor_velocity {c q : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v) (h : t ∈ Icc (0:ℝ) 10) :
    flowVelocity ht Bosch.D u t = 0 ∧ flowVelocity ht Bosch.Tm v t = 0 := by
  obtain ⟨a,b⟩ := survivor_rotate ht d h (LinearIsometryEquiv.neg ℝ)
  exact ⟨(zero_velocity ht Bosch.D (d.du t h).1 (d.fraction h) a).2.2,
    (zero_velocity ht Bosch.Tm (d.dv t h).1 (d.flip.fraction h) b).2.2⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
