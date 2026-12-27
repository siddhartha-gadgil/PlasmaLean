/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceProbe

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {rate : Fin 6 → ℝ → ℝ} {δ : ℝ}

theorem Test.weighted {φ : Weight} (w : Test φ) (t : ℝ) (y : Total) :
    Integrable (fun z => y z * eval φ t z) ν := by
  obtain ⟨C,b⟩ := w.bound
  exact (L1.integrable_coeFn y).mul_bdd (w.eval_cont t).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Complex.norm_real] using b t z)

theorem Entropy.jensen (b : Entropy) (h : ∀ i, Measurable (rate i))
    (pd : 0 < δ) (y : Total) :
    ∀ᵐ z ∂ν, b.grad (y z) * (multi h δ).generator 1 δ y z ≤
      (multi h δ).generator 1 δ (b.lift y) z := by
  filter_upwards [(multi h δ).generator_ae 1 δ y,(multi h δ).generator_ae 1 δ (b.lift y),
    b.lift_ae y,ae_all_iff.mpr fun j => ((multi h δ).mp j).quasiMeasurePreserving.ae
      (b.lift_ae y)] with z l r e c
  have k := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    b.tangent (y z) (y ((multi h δ).phase j z))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Turn,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at k
  rw [l,r,e,← mul_div_assoc]
  simp_rw [c]
  apply div_le_div_of_nonneg_right _ pd.le
  linarith

theorem Entropy.dissipate (b : Entropy) (h : ∀ i, Measurable (rate i))
    (pd : 0 < δ) (y z : Total) {φ : Weight} (w : Test φ) (t : ℝ)
    (pos : ∀ u, 0 ≤ eval φ t u)
    (rad : ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    moment φ t (b.term y (z + (multi h δ).generator 1 δ y)) ≤
      moment φ t (b.term y z) := by
  obtain ⟨i,g⟩ := generator_zero h δ (b.lift y) (eval φ t)
    (fun j u => rad u.2.1 u.1 _ _ (multi_norm h δ j u)) (w.weighted _ _)
  unfold moment
  refine (integral_mono_ae (w.weighted _ _) ((w.weighted t (b.term y z)).add i) ?_).trans_eq ?_
  · filter_upwards [b.jensen h pd y,b.term_ae y z,b.term_ae y (z+(multi h δ).generator 1 δ y),
      Lp.coeFn_add z ((multi h δ).generator 1 δ y)] with u l a e f
    rw [e,f,Pi.add_apply,mul_add,add_mul,Pi.add_apply,a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right l (pos _))
  simp only [Pi.add_apply]
  rw [integral_add (w.weighted _ _) i,g,add_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
