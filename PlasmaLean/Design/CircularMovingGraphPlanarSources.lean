/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarMaxwell

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {α : Type*} [MeasurableSpace α] {T D N A C M : ℝ}

/-- All charged species can be combined in the measure m. The fields
E and B here are the full fields, including free waves. -/
structure Sources (α : Type*) [MeasurableSpace α] where
  v : α → Space
  q : α → ℝ
  K : α → ℝ
  m : ℝ × ℝ → Measure α
  E : ℝ × ℝ → Space
  B : ℝ × ℝ → Space

namespace Sources
variable (s : Sources α)

def energy (z : ℝ × ℝ) :=
  (‖s.E z‖^2+‖s.B z‖^2)/2 + ∫ p, 1+s.K p ∂s.m z

def flux (z : ℝ × ℝ) :=
  cross (s.E z) (s.B z) 2 + ∫ p, s.v p 2*(1+s.K p) ∂s.m z

def current (i : Fin 3) (z : ℝ × ℝ) :=
  ∫ p, s.q p*s.v p i ∂s.m z

def charge (z : ℝ × ℝ) := ∫ p, s.q p ∂s.m z
def amount (z : ℝ × ℝ) := ∫ p, |s.q p| ∂s.m z

structure Dispersion (C : ℝ) : Prop where
  speed : ∀ p, ‖s.v p‖ < 1
  rate : ∀ p, |s.q p| * (‖s.v p‖ / √(1-‖s.v p‖^2)) ≤ C*(1+s.K p)
  moment : ∀ z, Integrable (fun p => 1+s.K p) (s.m z)
  transfer : ∀ z, Integrable (fun p => s.v p 2*(1+s.K p)) (s.m z)
  count : ∀ z, Integrable s.q (s.m z)

theorem component (pc : 0 ≤ C) (d : s.Dispersion C) {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {σ : ℝ} (sg : σ = 1 ∨ σ = -1) (z : ℝ × ℝ) :
    |s.current i z| ≤ C*(s.energy z-σ*s.flux z) := by
  apply null_current (s.E z) (s.B z) s.v (fun p => s.v p i) s.q s.K pc sg
    (d.moment z) (d.transfer z) (ae_of_all _ d.speed) _ (ae_of_all _ d.rate)
  filter_upwards with p
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  rcases hi with rfl|rfl <;> nlinarith [sq_nonneg (s.v p 0),sq_nonneg (s.v p 1)]

theorem characteristic (pc : 0 ≤ C) (d : s.Dispersion C) {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {σ : ℝ} {R : ℝ → ℝ} (l : LocallyIntegrable R volume)
    (w : WeakTransport T σ (s.current i) R) :
    Characteristic T σ C s.energy s.flux R := by
  refine ⟨l,s.current i,w,ae_of_all _ fun z => ?_⟩
  exact ⟨by simpa using s.component pc d hi (Or.inl rfl) z,
    by simpa using s.component pc d hi (Or.inr rfl) z⟩

theorem inventory (d : s.Dispersion C) (z : ℝ × ℝ) :
    |s.charge z| ≤ s.amount z ∧ |s.current 2 z| ≤ s.amount z := by
  constructor
  · simpa [charge,amount,Real.norm_eq_abs] using norm_integral_le_integral_norm s.q (μ := s.m z)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (d.count z).abs
  filter_upwards with p
  have h := d.speed p
  have e : |s.v p 2| ≤ 1 := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] at sq
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s.v p 0),sq_nonneg (s.v p 1)]
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) e

end Sources

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
