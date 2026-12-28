/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbProfile

/-! # Orthogonality to all radial, first and second moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

/-- A single coordinate reflection leaves both requested coordinates
fixed, including the diagonal case. -/
theorem unused_coordinate (j k : Fin 3) : ∃ l : Fin 3, j ≠ l ∧ k ≠ l := by
  by_cases a : j = 0 ∨ k = 0
  · by_cases b : j = 1 ∨ k = 1
    · exact ⟨2,by omega⟩
    exact ⟨1,by omega⟩
  exact ⟨0,by omega⟩

variable {D : Set Space} {δ : ℝ} (a : Profile D δ)

theorem Profile.cancel (x : Space) (i : Fin 6) {g : Space → ℝ} (j : Fin 3)
    (e : ∀ p, g (flip j p) = g p) :
    (∫ p, a.weight (x,i,p) * g p) = 0 := by
  let f := fun p => a.weight (x,i,p) * g p
  have k : ∫ p, f (flip j p) = ∫ p, f p :=
    (flip j).measurePreserving.integral_comp (flip j).toMeasurableEquiv.measurableEmbedding f
  simp only [f,a.odd,e,neg_mul,integral_neg] at k
  linarith

theorem Profile.preserve (x : Space) (i : Fin 6) {g : Space → ℝ} (j : Fin 3)
    (e : ∀ p, g (flip j p) = g p) (h : Integrable g) :
    Integrable (fun p => (1 + a.weight (x,i,p)) * g p) ∧
    (∫ p, (1 + a.weight (x,i,p)) * g p) = ∫ p, g p := by
  have b : Integrable (fun p => a.weight (x,i,p) * g p) := by
    have m : Measurable (fun p => a.weight (x,i,p)) := a.meas.comp (by fun_prop)
    exact h.bdd_mul m.aestronglyMeasurable (Eventually.of_forall fun p => a.bound _)
  simp only [add_mul,one_mul]
  exact ⟨h.add b,by rw [integral_add h b,a.cancel x i j e,add_zero]⟩

theorem Profile.weighted_integrable (x : Space) (i : Fin 6) {u : Space → ℝ}
    (c : Continuous u) (k : HasCompactSupport u) {g : Space → ℝ} (cg : Continuous g) :
    Integrable (fun y => (1+a.weight (x,i,y))*u y*g y) := by
  have b : Integrable (fun y => u y*g y) :=
    (c.mul cg).integrable_of_hasCompactSupport k.mul_right
  have m : Measurable (fun p => a.weight (x,i,p)) := a.meas.comp (by fun_prop)
  have e : Integrable (fun y => a.weight (x,i,y) * (u y*g y)) :=
    b.bdd_mul m.aestronglyMeasurable (Eventually.of_forall fun y => a.bound _)
  simp only [mul_assoc,add_mul,one_mul]
  exact b.add e

/-- Equality of all moments up through degree two with an arbitrary
continuous radial factor. This includes relativistic moment weights. -/
def LowMoments (u v : Space → ℝ) : Prop :=
  ∀ g : Space → ℝ, Continuous g → (∀ p q, ‖p‖ = ‖q‖ → g p = g q) →
    (∫ p, v p * g p) = (∫ p, u p * g p) ∧
    (∀ j, (∫ p, v p * (g p * p j)) = ∫ p, u p * (g p * p j)) ∧
    (∀ j k, (∫ p, v p * (g p * p j * p k)) = ∫ p, u p * (g p * p j * p k))

theorem Profile.low (x : Space) (i : Fin 6) {u : Space → ℝ}
    (c : Continuous u) (k : HasCompactSupport u)
    (p : ∀ p q, ‖p‖ = ‖q‖ → u p = u q) :
    LowMoments u (fun y => (1 + a.weight (x,i,y)) * u y) := by
  intro g cg rg
  have eq (h : Space → ℝ) (ch : Continuous h) (l : Fin 3)
      (e : ∀ y, h (flip l y) = h y) :
      (∫ y, (1+a.weight (x,i,y))*u y*h y) = ∫ y, u y*h y := by
    simp_rw [mul_assoc]
    exact (a.preserve x i (g:=fun y => u y*h y) l
      (fun y => by rw [p _ _ ((flip l).norm_map y), e])
      ((c.mul ch).integrable_of_hasCompactSupport k.mul_right)).2
  refine ⟨eq g cg 0 (fun y => rg _ _ ((flip 0).norm_map y)),?_,?_⟩
  · intro j
    obtain ⟨l,h,_⟩ := unused_coordinate j j
    exact eq _ (by fun_prop) l (fun y => by rw [rg _ _ ((flip l).norm_map y),
      flip_apply,ite_eq_right h])
  intro j k
  obtain ⟨l,h,d⟩ := unused_coordinate j k
  exact eq _ (by fun_prop) l (fun y => by rw [rg _ _ ((flip l).norm_map y),
    flip_apply,flip_apply,ite_eq_right h,ite_eq_right d])

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
