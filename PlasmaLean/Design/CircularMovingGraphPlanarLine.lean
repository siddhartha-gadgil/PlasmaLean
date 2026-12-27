/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarVertical

/-! # A cap-independent planar Maxwell estimate on the full line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T A M C : ℝ}

private theorem line_pair {x y b : ℝ} (p : |x+y| ≤ b) (m : |x-y| ≤ b) :
    |x| ≤ b ∧ |y| ≤ b := by
  rw [abs_le] at p m
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem line_norm {v : Space} {b : ℝ} (x : |v 0| ≤ b) (y : |v 1| ≤ b)
    (z : |v 2| ≤ b/2) : ‖v‖ ≤ 3*b/2 := by
  have r := (abs_nonneg _).trans x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) x 2,pow_le_pow_left₀ (abs_nonneg _) y 2,
    pow_le_pow_left₀ (abs_nonneg _) z 2]

namespace Sources
variable {α : Type*} [MeasurableSpace α] (s : Sources α)

/-- The transverse and normal driven fields satisfy the same uniform estimate on
the entire line. The signed charge flux is included through a zero-launch
continuity law, with no spatial integrability imposed at infinity. -/
theorem line (pt : 0 ≤ T) (pc : 0 ≤ C)
    (d : s.Dispersion C) (q : ∀ y, |s.q y| ≤ C*(1+s.K y))
    (v : Measurable (fun y => s.v y 2))
    (law : EnergyLaw T A M s.energy s.flux) (neutral : ChargeLaw T s.charge (s.current 2))
    (j : LocallyIntegrable (s.current 2) (slab T)) (E B : ℝ → Space)
    (p1 : s.Wave T 1 0 (fun x => E x 0 + B x 1))
    (m1 : s.Wave T (-1) 0 (fun x => E x 0 - B x 1))
    (p2 : s.Wave T 1 1 (fun x => E x 1 - B x 0))
    (m2 : s.Wave T (-1) 1 (fun x => E x 1 + B x 0))
    (e3 : s.Wave T 0 2 (fun x => E x 2)) (nb : ∀ᵐ x, B x 2 = 0) :
    ∀ᵐ x, ‖E x‖ ≤ 3*(C*(2*A*T + M*T^2))/2 ∧ ‖B x‖ ≤ 3*(C*(2*A*T + M*T^2))/2 := by
  have e := vertical_bound pt law pc (ae_of_all _ fun z => And.intro
    (by simpa using s.normal_component pc d q v (Or.inl rfl) z)
    (by simpa using s.normal_component pc d q v (Or.inr rfl) z))
    neutral j e3.2 e3.1
  have a := s.characteristic pc d (Or.inl rfl) p1.1 p1.2
  have b := s.characteristic pc d (Or.inl rfl) m1.1 m1.2
  have c := s.characteristic pc d (Or.inr rfl) p2.1 p2.2
  have h := s.characteristic pc d (Or.inr rfl) m2.1 m2.2
  filter_upwards [nb,e,a.bound pt pc law (Or.inl rfl),b.bound pt pc law (Or.inr rfl),
    c.bound pt pc law (Or.inl rfl),h.bound pt pc law (Or.inr rfl)] with x z ez u w l r
  obtain ⟨x₀,y₁⟩ := line_pair u w
  obtain ⟨x₁,y₀⟩ := line_pair r l
  exact ⟨line_norm x₀ x₁ ez,line_norm y₀ y₁ (by rw [z,abs_zero]; exact (abs_nonneg _).trans ez)⟩

end Sources

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
