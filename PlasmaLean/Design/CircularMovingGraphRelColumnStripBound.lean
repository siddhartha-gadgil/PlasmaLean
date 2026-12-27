/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripPoint

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T σ η L R M P C : ℝ} {U : ℝ → Y → ℝ} {G : ℝ × Space → ℝ} {ρ : Space → ℝ}

def Bound (T C : ℝ) (f : Pair → ℝ) : Prop :=
  Integrable f (law T) ∧ (∫ z, f z ∂law T) ≤ C

theorem Bound.mono {f g : Pair → ℝ} {A : ℝ}
    (b : Bound T A g) (a : Measurable f) (p : ∀ z, 0 ≤ f z)
    (h : ∀ z, f z ≤ g z) (u : A ≤ C) : Bound T C f := by
  have i := b.1.mono' a.aestronglyMeasurable (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (p x)).le.trans (h x))
  exact ⟨i,(integral_mono i b.1 h).trans (b.2.trans u)⟩

theorem major_bound {F : Front.Phase → ℝ}
    (a : |σ| = 1) (p : 0 < η) (t : 0 ≤ T) (w : Weight η R L M ρ)
    (b : Integrable (Front.band 2 σ η ρ F) (Front.region T R) ∧
      (∫ x, Front.band 2 σ η ρ F x ∂Front.region T R) ≤ C*η^2) :
    Bound T ((1+rateFactor)*C + 2*T*M) (major σ η R L ρ F) := by
  obtain ⟨m,h⟩ := floor_mass a p t w.finite
  obtain ⟨i,e⟩ := lift b.1 p
  obtain ⟨j,u⟩ := lift_right b.1 p
  obtain ⟨k,v⟩ := lift m p
  have q := i.add (j.const_mul rateFactor)
  simp only [Pi.add_def] at q
  refine ⟨(q.div_const _).add (k.div_const _),?_⟩
  unfold major
  dsimp only
  rw [integral_add (q.div_const _) (k.div_const _),integral_div,integral_div,
    integral_add i (j.const_mul _),integral_const_mul,e,u,v,h]
  have := rate_pos
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ (by positivity : 0 < η^2),← one_add_mul]
    exact (mul_le_mul_of_nonneg_left b.2 (by positivity : 0 ≤ 1+rateFactor)).trans_eq (by ring)
  rw [div_le_iff₀ p]
  exact (mul_le_mul_of_nonneg_left w.estimate (by positivity : 0 ≤ T*(2*η))).trans_eq (by ring)

theorem term_bound (d : η ≤ 1) (p : 0 < η) (w : Weight η R L M ρ)
    (l : 0 ≤ L) (g : Regular L G) (a : |σ| = 1) (s : P + 1 ≤ R)
    (t : 0 ≤ T) (u : Measurable (Function.uncurry U))
    (b : Integrable (Front.band 2 σ η ρ (delta U G)) (Front.region T R) ∧
      (∫ x, Front.band 2 σ η ρ (delta U G) x ∂Front.region T R) ≤ C*η^2) :
    Bound T ((1+rateFactor)*C + 2*T*M) (term σ P η ρ U) := by
  apply (major_bound a p t w b).mono _ _ (pointwise d p w l g a s) le_rfl
  · exact ((flag_meas σ η).comp (by unfold left; fun_prop :
      Measurable (fun z : Pair => (left z).1))).mul (base_meas P η u w.meas)
  exact fun z => mul_nonneg (flag_nonneg _ _ _) (base_pos p w.pos z)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
