/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Forced linear energy bounds for the two pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.LinearEnergy

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def size (v : H) (w : Z) := Real.sqrt (‖v‖^2 + ‖w‖^2)

/-- On spectrally truncated states v is velocity and w comprises the fields,
pressures and moving surfaces. The two internal power
terms cancel by symmetry. P is any primitive of the forcing norm. -/
theorem forced {v k g : ℝ → H} {w r : ℝ → Z} {P : ℝ → ℝ} {T : ℝ} (time : 0 ≤ T)
    (dv : ∀ t ∈ Icc 0 T, HasDerivAt v (g t - k t) t)
    (dw : ∀ t ∈ Icc 0 T, HasDerivAt w (r t) t)
    (sym : ∀ t ∈ Icc 0 T, inner ℝ (v t) (k t) = inner ℝ (w t) (r t))
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt P ‖g t‖ t) :
    size (v T) (w T) - P T ≤ size (v 0) (w 0) - P 0 := by
  let F (e t : ℝ) := Real.sqrt (‖v t‖^2 + ‖w t‖^2 + e) - P t
  have reg (e : ℝ) (pe : 0 < e) : F e T ≤ F e 0 := by
    have d (t : ℝ) (ht : t ∈ Icc 0 T) :
        ∃ a ≤ 0, HasDerivAt (F e) a t := by
      have p : 0 < ‖v t‖^2 + ‖w t‖^2 + e := by positivity
      have der := ((((dv t ht).norm_sq.add (dw t ht).norm_sq).add_const e).sqrt
        p.ne').sub (dp t ht)
      refine ⟨_,?_,der⟩
      simp only [Pi.add_apply]
      rw [sub_nonpos, div_le_iff₀ (by positivity), inner_sub_right, sym t ht]
      have le : ‖v t‖ ≤ Real.sqrt (‖v t‖^2 + ‖w t‖^2 + e) := by
        exact (Real.le_sqrt (norm_nonneg _) p.le).mpr (by linarith [sq_nonneg ‖w t‖])
      linarith only [real_inner_le_norm (v t) (g t),
        mul_le_mul_of_nonneg_right le (norm_nonneg (g t))]
    have sub := interior_subset (s := Icc (0:ℝ) T)
    have mono : AntitoneOn (F e) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t ht => (d t ht).choose_spec.2.continuousAt.continuousWithinAt
      · exact fun t ht => (d t (sub ht)).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨a,ha,h⟩ := d t (sub ht)
        rw [h.deriv]
        exact ha
    exact mono (left_mem_Icc.mpr time) (right_mem_Icc.mpr time) time
  have lim (t : ℝ) : Tendsto (fun e => F e t) (𝓝[>] 0) (𝓝 (size (v t) (w t) - P t)) := by
    have c : Continuous (fun e => F e t) :=
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub continuous_const
    simpa only [F,size,add_zero] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  exact le_of_tendsto_of_tendsto (lim T) (lim 0) (eventually_mem_nhdsWithin.mono reg)


/-- Passing from bounded spectral intervals to the full energy space.
Only convergence at the two endpoints and of the integrated forcing is needed. -/
theorem forced_limit {v k g : ℕ → ℝ → H} {w r : ℕ → ℝ → Z} {P : ℕ → ℝ → ℝ}
    {T J : ℝ} {v₀ v₁ : H} {w₀ w₁ : Z} (time : 0 ≤ T)
    (dv : ∀ n t, t ∈ Icc 0 T → HasDerivAt (v n) (g n t - k n t) t)
    (dw : ∀ n t, t ∈ Icc 0 T → HasDerivAt (w n) (r n t) t)
    (sym : ∀ n t, t ∈ Icc 0 T → inner ℝ (v n t) (k n t) = inner ℝ (w n t) (r n t))
    (dp : ∀ n t, t ∈ Icc 0 T → HasDerivAt (P n) ‖g n t‖ t)
    (iv : Tendsto (fun n => v n 0) atTop (𝓝 v₀))
    (iw : Tendsto (fun n => w n 0) atTop (𝓝 w₀))
    (fv : Tendsto (fun n => v n T) atTop (𝓝 v₁))
    (fw : Tendsto (fun n => w n T) atTop (𝓝 w₁))
    (imp : Tendsto (fun n => P n T - P n 0) atTop (𝓝 J)) :
    size v₁ w₁ ≤ size v₀ w₀ + J := by
  apply le_of_tendsto_of_tendsto ((fv.norm.pow 2).add (fw.norm.pow 2)).sqrt
    (((iv.norm.pow 2).add (iw.norm.pow 2)).sqrt.add imp)
  filter_upwards with n
  change size (v n T) (w n T) ≤ size (v n 0) (w n 0) + (P n T - P n 0)
  linarith only [forced time (dv n) (dw n) (sym n) (dp n)]

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ Z] in
/-- In mass units M is the squared magnetic variation divided by μ₀,
D the squared L² surface norm, B the signed curvature term, C the
compression energy and S the squared H^(1/2) norm of both normal traces. -/
theorem observables {v : H} {w : Z} {M D B C S K ε L R : ℝ}
    (em : 0 ≤ M) (ec : 0 ≤ C) (pk : 0 ≤ K) (pl : 0 ≤ L)
    (gap : D ≤ ε*M) (small : K*ε ≤ 1/2) (curv : -K*D ≤ B)
    (surface : S ≤ L*M) (form : ‖w‖^2 = M+C+B)
    (bound : size v w ≤ R) :
    ‖v‖^2 + M/2 + C ≤ R^2 ∧ S ≤ 2*L*R^2 := by
  have h := pow_le_pow_left₀ (show 0 ≤ size v w from Real.sqrt_nonneg _) bound 2
  unfold size at h
  rw [Real.sq_sqrt (by positivity)] at h
  have a : ‖v‖^2 + M/2 + C ≤ R^2 := by
    linarith only [h, form, curv, mul_le_mul_of_nonneg_left gap pk,
      mul_le_mul_of_nonneg_right small em]
  have b : M ≤ 2*R^2 := by linarith only [a,ec,sq_nonneg ‖v‖]
  exact ⟨a,by linarith only [surface, mul_le_mul_of_nonneg_left b pl]⟩

end PlasmaLean.Circular.LinearEnergy
