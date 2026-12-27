/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewEvolution
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Global wave evolution on an energy space embedded in the mass space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave
open Set
open scoped RealInnerProductSpace

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (c : ℝ)

/-- The energy position and mass velocity are continuous. Their derivatives
are tested in the mass space and through the adjoint embedding, respectively. -/
structure Solution (u₀ : V) (v₀ : H) (u : ℝ → V) (v : ℝ → H) : Prop where
  u_zero : u 0 = u₀
  v_zero : v 0 = v₀
  cu : ContinuousOn u (Ici 0)
  cv : ContinuousOn v (Ici 0)
  du : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => J (u s)) (v t) (Ici 0) t
  dv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => J.adjoint (v s))
    (-u t + c • J.adjoint (J (u t))) (Ici 0) t

private abbrev Pair (V H : Type) := WithLp 2 (V × H)

private def block : Pair V H →L[ℝ] Pair V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp
    (((-J.adjoint).comp (WithLp.sndL 2 ℝ V H)).prod (J.comp (WithLp.fstL 2 ℝ V H)))

private def perturb : Pair V H →L[ℝ] Pair V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp
    ((0 : Pair V H →L[ℝ] V).prod ((c • J).comp (WithLp.fstL 2 ℝ V H)))

private theorem skew (x : Pair V H) : ⟪block J x,x⟫ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪-J.adjoint x.snd,x.fst⟫ + ⟪J x.fst,x.snd⟫ = 0
  rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,real_inner_comm,neg_add_cancel]

private theorem block_inj (inj : Function.Injective J) (dense : DenseRange J) :
    Function.Injective (block J) := by
  intro x y e
  have a : J x.fst = J y.fst := congrArg (fun z : Pair V H => z.snd) e
  have b : -J.adjoint x.snd = -J.adjoint y.snd := congrArg (fun z : Pair V H => z.fst) e
  have u : x.snd = y.snd := by
    apply ext_inner_right ℝ
    intro z
    refine dense.induction_on (p := fun w => ⟪x.snd,w⟫ = ⟪y.snd,w⟫) z
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro w
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
      neg_injective b]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective (Prod.ext (inj a) u)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem perturb_norm : ‖perturb J c‖ ≤ |c| *‖J‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have n : ‖perturb J c x‖ = ‖c • J x.fst‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:V)‖^2 + ‖c • J x.fst‖^2 = _
    simp
  rw [n,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le V x) (norm_nonneg _))) (abs_nonneg _)

private theorem pair_rhs (x : Pair V H) :
    x + block J (perturb J c x) =
      WithLp.toLp 2 ((-(-x.fst + c • J.adjoint (J x.fst))),x.snd) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  apply Prod.ext
  · change x.fst + -J.adjoint (c • J x.fst) = -(-x.fst + c • J.adjoint (J x.fst))
    rw [map_smul,neg_add,neg_neg]
  · change x.snd + J 0 = x.snd
    rw [map_zero,add_zero]

private theorem pack {u₀ : V} {v₀ : H} {u : ℝ → V} {v : ℝ → H}
    (s : Solution J c u₀ v₀ u v) :
    Skew.Solution (block J) (perturb J c) (WithLp.toLp 2 (u₀,v₀))
      (fun t => WithLp.toLp 2 (u t,v t)) := by
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap
  refine ⟨by simp only [s.u_zero,s.v_zero], P.continuous.comp_continuousOn (s.cu.prodMk s.cv),?_⟩
  intro t ht
  rw [pair_rhs]
  exact P.hasFDerivAt.comp_hasDerivWithinAt t ((s.dv t ht).neg.prodMk (s.du t ht))

private theorem unpack {u₀ : V} {v₀ : H} {w : ℝ → Pair V H}
    (s : Skew.Solution (block J) (perturb J c) (WithLp.toLp 2 (u₀,v₀)) w) :
    Solution J c u₀ v₀ (fun t => (w t).fst) (fun t => (w t).snd) := by
  let P := WithLp.fstL 2 ℝ V H
  let Q := WithLp.sndL 2 ℝ V H
  refine ⟨congrArg P s.1, congrArg Q s.1,P.continuous.comp_continuousOn s.2.1,
    Q.continuous.comp_continuousOn s.2.1,?_,?_⟩
  · intro t ht
    have d := s.2.2 t ht
    rw [pair_rhs] at d
    exact Q.hasFDerivAt.comp_hasDerivWithinAt t d
  · intro t ht
    have d := s.2.2 t ht
    rw [pair_rhs] at d
    have e := (P.hasFDerivAt.comp_hasDerivWithinAt t d).neg
    change HasDerivWithinAt (fun s => - -J.adjoint (w s).snd)
      (- -(-(w t).fst + c • J.adjoint (J (w t).fst))) (Ici 0) t at e
    simpa only [neg_neg] using e

/-- Global existence and uniqueness for arbitrary initial energy and mass data.
Neither a bounded inverse of J nor differentiability of the trajectories in
their original norms is required. -/
theorem evolution (inj : Function.Injective J) (dense : DenseRange J) (u₀ : V) (v₀ : H) :
    ∃ u v, Solution J c u₀ v₀ u v ∧
      (∀ t : ℝ, 0 ≤ t → ‖u t‖^2 + ‖v t‖^2 ≤
        Real.exp (2 * |c| * ‖J‖ * t) * (‖u₀‖^2 + ‖v₀‖^2)) ∧
      ∀ f g, Solution J c u₀ v₀ f g → EqOn u f (Ici 0) ∧ EqOn v g (Ici 0) := by
  obtain ⟨w,s,b,uniq⟩ := Skew.evolution (block J) (skew J) (perturb J c)
    (block_inj J inj dense) (WithLp.toLp 2 (u₀,v₀))
  refine ⟨_,_,unpack J c s,?_,?_⟩
  · intro t ht
    have h := pow_le_pow_left₀ (norm_nonneg _) (b t ht) 2
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [← two_mul, mul_assoc 2, mul_assoc 2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (perturb_norm J c) ht) (by norm_num)
  · intro f g sol
    have eq := uniq _ (pack J c sol)
    exact ⟨fun t ht => congrArg (WithLp.fstL 2 ℝ V H) (eq ht),
      fun t ht => congrArg (WithLp.sndL 2 ℝ V H) (eq ht)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave
