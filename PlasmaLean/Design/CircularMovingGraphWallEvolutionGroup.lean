/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolution

/-! # The global linear solution group -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {J : R →L[ℝ] E} {x z : R} {y w : E} {f a : ℝ → R} {g d : ℝ → E}

theorem Global.add (r : Global J x y f g) (s : Global J z w a d) :
    Global J (x+z) (y+w) (fun t => f t+a t) (fun t => g t+d t) := by
  refine ⟨by rw [r.u_zero,s.u_zero],by rw [r.v_zero,s.v_zero],r.cu.add s.cu,r.cv.add s.cv,?_,?_⟩
  · intro t
    simpa only [map_add] using! (r.du t).add (s.du t)
  intro t
  simp only [map_add]
  have e := (r.dv t).add (s.dv t)
  convert e using 1
  abel

theorem Global.scale (r : Global J x y f g) (k : ℝ) :
    Global J (k • x) (k • y) (fun t => k • f t) (fun t => k • g t) := by
  refine ⟨by rw [r.u_zero],by rw [r.v_zero],r.cu.const_smul k,r.cv.const_smul k,?_,?_⟩
  · intro t
    simpa only [map_smul] using! (r.du t).const_smul k
  intro t
  simpa only [map_smul,smul_add,smul_neg] using! (r.dv t).const_smul k

theorem Global.translate (r : Global J x y f g) (k : ℝ) :
    Global J (f k) (g k) (fun t => f (t+k)) (fun t => g (t+k)) := by
  refine ⟨by simp,by simp,r.cu.comp (continuous_id.add continuous_const),
    r.cv.comp (continuous_id.add continuous_const),?_,?_⟩
  · intro t
    simpa only [Function.comp_def,one_smul] using!
      (r.du (t+k)).scomp t (h := fun t => t+k) ((hasDerivAt_id' t).add_const k)
  intro t
  simpa only [Function.comp_def,one_smul] using!
    (r.dv (t+k)).scomp t (h := fun t => t+k) ((hasDerivAt_id' t).add_const k)


theorem Global.bound (r : Global J x y f g) (j : ‖J‖ ≤ 1) (t : ℝ) :
    ‖(f t,g t)‖ ≤ (3 + 2 * |t|)*‖(x,y)‖ := by
  have c (a) : ‖J a‖ ≤ ‖a‖ := (J.le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg _) j)
  let M := ‖(x,y)‖
  have m : 0 ≤ M := norm_nonneg _
  have h (s) : ‖g s‖^2 + (‖f s‖^2 - ‖J (f s)‖^2) ≤ (2*M)^2 := by
    rw [r.energy]
    have a : ‖x‖ ≤ M := norm_fst_le (x,y)
    have b : ‖y‖ ≤ M := norm_snd_le (x,y)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) a 2,pow_le_pow_left₀ (norm_nonneg _) b 2,
      sq_nonneg ‖J x‖]
  have v (s) : ‖g s‖ ≤ 2*M := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (le_add_of_nonneg_right (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (c _) 2))).trans (h s)
  have d := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (r.du z).hasDerivWithinAt) (fun z _ => v z)
    (convex_univ (𝕜 := ℝ) (E := ℝ)) (mem_univ (0:ℝ)) (mem_univ t)
  rw [r.u_zero,sub_zero,Real.norm_eq_abs] at d
  have a : ‖J (f t)‖ ≤ M + 2*M*|t| := by
    have b : ‖J x‖ ≤ M := (c x).trans (norm_fst_le (x,y))
    linarith [norm_sub_norm_le (J (f t)) (J x)]
  rw [Prod.norm_def]
  change max ‖f t‖ ‖g t‖ ≤ (3 + 2 * |t|)*M
  apply max_le
  · have k : ‖f t‖ ≤ 2*M + ‖J (f t)‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [h t,sq_nonneg ‖g t‖,mul_nonneg m (norm_nonneg (J (f t)))]
    linarith
  · linarith [v t,mul_nonneg m (abs_nonneg t)]

structure WaveGroup (J : R →L[ℝ] E) where
  run : ℝ → R × E →L[ℝ] R × E
  start : ∀ x, run 0 x = x
  law : ∀ s t x, run (s+t) x = run s (run t x)
  continuous : ∀ x, Continuous (fun t => run t x)
  solve : ∀ x y f g, Global J x y f g ↔ ∀ t, run t (x,y) = (f t,g t)

theorem group_exists (inj : Function.Injective J) (den : DenseRange J) (j : ‖J‖ ≤ 1) :
    Nonempty (WaveGroup J) := by
  choose F G h w using fun z : R × E => global_wave inj den z.1 z.2
  let L (t : ℝ) : R × E →ₗ[ℝ] R × E :=
    { toFun := fun z => (F z t,G z t)
      map_add' := by
        intro a b
        obtain ⟨l,r⟩ := w (a+b) _ _ ((h a).add (h b))
        rw [l,r]
        rfl
      map_smul' := by
        intro k a
        obtain ⟨l,r⟩ := w (k • a) _ _ ((h a).scale k)
        rw [l,r]
        rfl }
  let M (t) := (L t).mkContinuous (3+2*|t|) (fun z => (h z).bound j t)
  refine ⟨M,fun z => Prod.ext (h z).u_zero (h z).v_zero,?_,
    fun z => (h z).cu.prodMk (h z).cv,?_⟩
  · intro s t z
    obtain ⟨l,r⟩ := w (M t z) _ _ ((h z).translate t)
    exact Prod.ext (congrFun l.symm s) (congrFun r.symm s)
  intro a b f g
  constructor
  · intro r t
    obtain ⟨l,k⟩ := w (a,b) _ _ r
    exact Prod.ext (congrFun l t) (congrFun k t)
  intro e
  have l : F (a,b) = f := funext fun t => congrArg Prod.fst (e t)
  have k : G (a,b) = g := funext fun t => congrArg Prod.snd (e t)
  rw [← l,← k]
  exact h (a,b)

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
