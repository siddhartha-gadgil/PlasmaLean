/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarTransport

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T D N A C M : ℝ} {U F : ℝ × ℝ → ℝ}

private theorem components {a b L : ℝ} (p : |a+b| ≤ L) (m : |a-b| ≤ L) :
    |a| ≤ L ∧ |b| ≤ L := by
  rw [abs_le] at p m
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem three (v : Space) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0),abs_nonneg (v 1),abs_nonneg (v 2)]

/-- The planar driven Maxwell bound on one period. The constants use only
initial energy, positive production, the speed-energy comparison, the
charged inventory, period and terminal time. -/
theorem maxwell_bound (pt : 0 ≤ T) (pc : 0 ≤ C) (pd : 0 < D)
    (law : EnergyLaw T A M U F) (E B : ℝ → Space)
    (p1 : Characteristic T 1 C U F (fun x => E x 0 + B x 1))
    (m1 : Characteristic T (-1) C U F (fun x => E x 0 - B x 1))
    (p2 : Characteristic T 1 C U F (fun x => E x 1 - B x 0))
    (m2 : Characteristic T (-1) C U F (fun x => E x 1 + B x 0))
    (nb : ∀ᵐ x ∂volume.restrict (Ioc 0 D), B x 2 = 0)
    {ρ : ℝ → ℝ} (ie : IntegrableOn (fun x => E x 2) (Ioc 0 D))
    (i : IntegrableOn ρ (Ioc 0 D)) (mass : (∫ x in Ioc 0 D, |ρ x|) ≤ N)
    (gauss : ∀ x ∈ Ioc 0 D, ∀ y ∈ Ioc 0 D, E x 2 - E y 2 = ∫ z in y..x, ρ z)
    {J : ℝ → ℝ → ℝ}
    (mean : (∫ x in Ioc 0 D, E x 2) = -(∫ t in Ioc 0 T, ∫ x in Ioc 0 D, J t x))
    (count : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x in Ioc 0 D, |J t x|) ≤ N) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 D),
      ‖E x‖ + ‖B x‖ ≤ 4*C*(2*A*T + M*T^2) + N + N*T/D := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,nb,
    ae_restrict_of_ae (p1.bound pt pc law (Or.inl rfl)),
    ae_restrict_of_ae (m1.bound pt pc law (Or.inr rfl)),
    ae_restrict_of_ae (p2.bound pt pc law (Or.inl rfl)),
    ae_restrict_of_ae (m2.bound pt pc law (Or.inr rfl))] with x hx hb a b c d
  have z := longitudinal pt pd ie i mass gauss mean count hx
  obtain ⟨a₁,b₁⟩ := components a b
  obtain ⟨a₂,b₂⟩ := components d c
  have h := three (B x)
  rw [hb,abs_zero] at h
  linarith [three (E x)]

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
