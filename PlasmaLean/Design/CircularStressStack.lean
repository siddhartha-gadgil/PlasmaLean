/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressStackWeak

/-! # Distributional magnetic and stress balance for three vacuum regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open Set Filter Topology MeasureTheory PhaseData Fields.QSRank
open scoped Classical

variable {R z S w : ℝ → ℝ → ℝ} {U V W : Set Space} {F G H : Space → Space}

/-- Both pressure jumps use the same middle field throughout the closed shell. -/
theorem stack_balance (d : StackDomains R z S w U V W)
    (vf : VacuumField U F) (vg : VacuumField V G) (vh : VacuumField W H)
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = G (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = G (torusMap S w y))
    (th : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = H (torusMap S w y))
    {μ p q r : ℝ} (pm : 0 < μ)
    (ji : ∀ y, ‖G (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(p-q))
    (jo : ∀ y, ‖H (torusMap S w y)‖^2 = ‖G (torusMap S w y)‖^2 + 2*μ*(q-r)) :
    Equilibrium (core S w ∪ W) μ
      ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => r)))
      ((core R z).piecewise F ((core S w).piecewise G H)) := by
  have a := vf.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have b := vg.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have c := vh.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  constructor
  · refine weak_stack d vf.isOpen vg.isOpen vh.isOpen a b c
      vf.div_eq_zero vg.div_eq_zero vh.div_eq_zero ?_ ?_
    · intro y
      obtain ⟨s,hs⟩ := tf y
      obtain ⟨t,ht⟩ := tgi y
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
    · intro y
      obtain ⟨s,hs⟩ := tgo y
      obtain ⟨t,ht⟩ := th y
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
  intro v
  have eq : (fun x => row μ ((core R z).piecewise (fun _ => p)
      ((core S w).piecewise (fun _ => q) (fun _ => r)) x) v
      ((core R z).piecewise F ((core S w).piecewise G H) x)) =
      (core R z).piecewise (row μ p v ∘ F)
        ((core S w).piecewise (row μ q v ∘ G) (row μ r v ∘ H)) := by
    funext x
    by_cases hx : x ∈ core R z
    · simp [hx,piecewise]
    by_cases hy : x ∈ core S w <;> simp [hx,hy,piecewise]
  rw [eq]
  exact weak_stack d vf.isOpen vg.isOpen vh.isOpen
    ((row_smooth μ p v).comp_contDiffOn a) ((row_smooth μ q v).comp_contDiffOn b)
    ((row_smooth μ r v).comp_contDiffOn c)
    (fun _ hx => row_div vf hx μ p v) (fun _ hx => row_div vg hx μ q v)
    (fun _ hx => row_div vh hx μ r v)
    (fun y => row_jump pm (ji y) (tf y) (tgi y) v)
    (fun y => row_jump pm (jo y) (tgo y) (th y) v)

/-- Apply the distributional balance theorem to a nested pair from the circular construction.
The exterior field only needs to be defined on the open collar W. -/
theorem nested_balance {P : Poly} {a b ε ι κ L μ p q r : ℝ}
    (hh : IsHarmonic P) (i : IrrationalTorus P R z ι) (o : IrrationalTorus P S w κ)
    (c : NestedCores (L • target P) R z S w a b ε)
    (vg : VacuumField V G) (vh : VacuumField W H)
    (shell : closure (core S w) \ core R z ⊆ V)
    (inside : range (torusMap R z) ⊆ V) (outside : range (torusMap S w) ⊆ V ∩ W)
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = G (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = G (torusMap S w y))
    (th : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = H (torusMap S w y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖G (torusMap R z y)‖^2 = ‖(L • target P) (torusMap R z y)‖^2 + 2*μ*(p-q))
    (jo : ∀ y, ‖H (torusMap S w y)‖^2 = ‖G (torusMap S w y)‖^2 + 2*μ*(q-r)) :
    Equilibrium (core S w ∪ W) μ
      ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => r)))
      ((core R z).piecewise (L • target P) ((core S w).piecewise G H)) := by
  have d : StackDomains R z S w domain V W :=
    ⟨i.2.2.2.2.1,o.2.2.2.2.1,c.inner.op,c.outer.op,c.inner.compact,c.outer.compact,
      c.strict.1,c.inner.regular,shell,fun _ h =>
        ⟨c.outer.regular (subset_closure (c.surface_inside h)),inside h⟩,outside⟩
  exact stack_balance d (amplitude_vacuum hh L) vg vh (field_tangent i L) tgi tgo th pm ji jo

end PlasmaLean.Circular.Construction.Flow.Stress
