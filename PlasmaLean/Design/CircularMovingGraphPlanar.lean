/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarSources

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {α : Type*} [MeasurableSpace α] {T D N A C M : ℝ}
namespace Sources
variable (s : Sources α)

/-- An absolute charge inventory envelope, permitting a.e. time control with
a specified terminal trace. -/
def Budget (N D t : ℝ) : Prop :=
  IntegrableOn (fun x => s.amount (t,x)) (Ioc 0 D) ∧
  (∫ x in Ioc 0 D, s.amount (t,x)) ≤ N

theorem Budget.bound {s : Sources α} {t : ℝ} (h : s.Budget N D t)
    {g : ℝ → ℝ} (e : ∀ x, |g x| ≤ s.amount (t,x)) : (∫ x in Ioc 0 D, |g x|) ≤ N := by
  apply le_trans _ h.2
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le h.1
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_abs]
  exact e x

/-- A tested scalar transport of a driven component. -/
def Wave (T σ : ℝ) (i : Fin 3) (R : ℝ → ℝ) :=
  LocallyIntegrable R volume ∧ WeakTransport T σ (s.current i) R

/-- The bound on the driven fields uses the total energy law of the full
fields. It contains no momentum radius or free-wave derivative bound. -/
theorem pulse (pt : 0 ≤ T) (pc : 0 ≤ C) (pd : 0 < D)
    (d : s.Dispersion C) (law : EnergyLaw T A M s.energy s.flux) (E B : ℝ → Space)
    (p1 : s.Wave T 1 0 (fun x => E x 0 + B x 1))
    (m1 : s.Wave T (-1) 0 (fun x => E x 0 - B x 1))
    (p2 : s.Wave T 1 1 (fun x => E x 1 - B x 0))
    (m2 : s.Wave T (-1) 1 (fun x => E x 1 + B x 0))
    (nb : ∀ᵐ x ∂volume.restrict (Ioc 0 D), B x 2 = 0)
    (ie : IntegrableOn (fun x => E x 2) (Ioc 0 D))
    (i : IntegrableOn (fun x => s.charge (T,x)) (Ioc 0 D))
    (gauss : ∀ x ∈ Ioc 0 D, ∀ y ∈ Ioc 0 D, E x 2 - E y 2 = ∫ z in y..x, s.charge (T,z))
    (mean : (∫ x in Ioc 0 D, E x 2) =
      -(∫ t in Ioc 0 T, ∫ x in Ioc 0 D, s.current 2 (t,x)))
    (last : s.Budget N D T)
    (count : ∀ᵐ t ∂volume.restrict (Ioc 0 T), s.Budget N D t) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 D),
      ‖E x‖ + ‖B x‖ ≤ 4*C*(2*A*T + M*T^2) + N + N*T/D := by
  refine maxwell_bound pt pc pd law E B
    (s.characteristic pc d (Or.inl rfl) p1.1 p1.2)
    (s.characteristic pc d (Or.inl rfl) m1.1 m1.2)
    (s.characteristic pc d (Or.inr rfl) p2.1 p2.2)
    (s.characteristic pc d (Or.inr rfl) m2.1 m2.2)
    nb ie i (last.bound (fun _ => (s.inventory d _).1)) gauss
    (J := fun t x => s.current 2 (t,x)) mean ?_
  exact count.mono fun _ h => h.bound (fun _ => (s.inventory d _).2)
end Sources

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
