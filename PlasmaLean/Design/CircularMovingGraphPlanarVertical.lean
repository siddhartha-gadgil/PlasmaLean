/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarCharge

/-! # Normal field control on the full line without a periodicity assumption -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T A M C : ℝ} {ρ J U F : ℝ × ℝ → ℝ} {ψ R : ℝ → ℝ}

theorem vertical_pair (pt : 0 ≤ T) (law : EnergyLaw T A M U F) (pc : 0 ≤ C)
    (dom : ∀ᵐ z ∂slab T, |J z - ρ z| ≤ C*(U z - F z) ∧ |J z + ρ z| ≤ C*(U z + F z))
    (q : ChargeLaw T ρ J) (j : LocallyIntegrable J (slab T)) (w : WeakTransport T 0 J R)
    (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (h : ∀ x, 0 ≤ ψ x) :
    |∫ x, ψ x * R x| ≤ C*(2*A*T + M*T^2)/2 * (∫ x, ψ x) := by
  obtain ⟨i,l⟩ := null_triangle pt law c.continuous k h
  have tw (x : ℝ) : 2*|x| = |2*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [vertical_transport w c k,abs_neg,div_mul_eq_mul_div,le_div_iff₀' two_pos,
    tw,q.vertical j c.continuous k,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l pc)
  rw [← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (i.const_mul C)
  filter_upwards [dom] with z d
  rw [Real.norm_eq_abs,walls,mul_add,← mul_assoc,← mul_assoc C (U z + F z)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (h _),abs_of_nonneg (h _)]
  exact add_le_add (mul_le_mul_of_nonneg_right d.1 (h _)) (mul_le_mul_of_nonneg_right d.2 (h _))

theorem vertical_bound (pt : 0 ≤ T) (law : EnergyLaw T A M U F) (pc : 0 ≤ C)
    (dom : ∀ᵐ z ∂slab T, |J z - ρ z| ≤ C*(U z - F z) ∧ |J z + ρ z| ≤ C*(U z + F z))
    (q : ChargeLaw T ρ J) (j : LocallyIntegrable J (slab T)) (w : WeakTransport T 0 J R)
    (loc : LocallyIntegrable R volume) :
    ∀ᵐ x, |R x| ≤ C*(2*A*T + M*T^2)/2 :=
  ae_of_pair loc (fun _ => vertical_pair pt law pc dom q j w)

namespace Sources
variable {α : Type*} [MeasurableSpace α] (s : Sources α)

theorem normal_component (pc : 0 ≤ C) (d : s.Dispersion C)
    (q : ∀ y, |s.q y| ≤ C*(1+s.K y)) (v : Measurable (fun y => s.v y 2))
    {σ : ℝ} (sg : σ = 1 ∨ σ = -1) (z : ℝ × ℝ) :
    |s.current 2 z - σ*s.charge z| ≤ C*(s.energy z - σ*s.flux z) := by
  have sp (p : α) : |s.v p 2| ≤ 1 := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) (d.speed p).le 2
    simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] at sq
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s.v p 0),sq_nonneg (s.v p 1)]
  have i : Integrable (fun p => s.q p * s.v p 2) (s.m z) := by
    simp_rw [mul_comm (s.q _) _]
    exact (d.count z).bdd_mul v.aestronglyMeasurable
      (c:=1) (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact sp p)
  have cost : Integrable (fun p => C*((1+s.K p)-σ*(s.v p 2*(1+s.K p)))) (s.m z) :=
    ((d.moment z).sub ((d.transfer z).const_mul σ)).const_mul C
  rw [current,charge,← integral_const_mul,← integral_sub i ((d.count z).const_mul σ),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le cost ?_).trans ?_
  · filter_upwards with p
    have e : |s.v p 2-σ| = 1-σ*s.v p 2 := by
      rcases sg with rfl|rfl
      · rw [abs_of_nonpos (by linarith [(abs_le.mp (sp p)).2])]
        ring
      rw [abs_of_nonneg (by linarith [(abs_le.mp (sp p)).1])]
      ring
    rw [Real.norm_eq_abs,mul_comm σ (s.q p),← mul_sub,abs_mul,e]
    exact (mul_le_mul_of_nonneg_right (q p) (e ▸ abs_nonneg _)).trans_eq (by ring)
  rw [integral_const_mul,integral_sub (d.moment z) ((d.transfer z).const_mul σ),
    integral_const_mul,energy,flux]
  apply mul_le_mul_of_nonneg_left _ pc
  linarith [null_field (s.E z) (s.B z) sg]
end Sources

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
