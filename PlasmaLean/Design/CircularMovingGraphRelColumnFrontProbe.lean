/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFront

/-! # A decaying test on each side of a light front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

/-- Signed time since the front, normalized by its width. -/
def age (σ η : ℝ) (x : ℝ × ℝ) := (x.1-σ*x.2)/η

def profile (k u : ℝ) :=
  smoothTransition (2+2*u) * (exp (-u) * smoothTransition (k+1-u))

def probe (k σ η : ℝ) (x : ℝ × ℝ) := beta x.2 * profile k (age σ η x)

theorem profile_smooth (k : ℝ) : ContDiff ℝ ∞ (profile k) := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (c.comp (show ContDiff ℝ ∞ (fun u : ℝ => 2+2*u) by fun_prop)).mul
    ((contDiff_id.neg.exp).mul (c.comp (contDiff_const.sub contDiff_id)))

theorem profile_pos (k u : ℝ) : 0 ≤ profile k u :=
  mul_nonneg (smoothTransition.nonneg _) (mul_nonneg (exp_pos _).le
    (smoothTransition.nonneg _))

theorem probe_smooth (k σ η : ℝ) : ContDiff ℝ ∞ (probe k σ η) :=
  (beta_smooth.comp contDiff_snd).mul ((profile_smooth k).comp
    (show ContDiff ℝ ∞ (age σ η) by unfold age; fun_prop))

theorem probe_pos (k σ η : ℝ) (x : ℝ × ℝ) : 0 ≤ probe k σ η x :=
  mul_nonneg (beta_pos _).le (profile_pos _ _)

variable {u k σ η v δ : ℝ} {x : ℝ × ℝ}

theorem profile_off (h : u ≤ -1 ∨ k+1 ≤ u) : profile k u = 0 := by
  unfold profile
  rcases h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith : 2+2*u ≤ 0),zero_mul]
  rw [smoothTransition.zero_of_nonpos (by linarith : k+1-u ≤ 0),mul_zero,mul_zero]

theorem profile_le (k u : ℝ) : profile k u ≤ exp 1 := by
  by_cases h : u ≤ -1
  · rw [profile_off (.inl h)]
    exact (exp_pos _).le
  refine (mul_le_of_le_one_left
    (mul_nonneg (exp_pos _).le (smoothTransition.nonneg _))
    (smoothTransition.le_one _)).trans ?_
  exact (mul_le_of_le_one_right (exp_pos _).le
    (smoothTransition.le_one _)).trans (exp_le_exp.mpr (by linarith))

theorem profile_lower (hu : 0 ≤ u) (hk : u ≤ k) : exp (-k) ≤ profile k u := by
  rw [profile,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2+2*u),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ k+1-u),one_mul,mul_one]
  exact exp_le_exp.mpr (by linarith)

theorem profile_decay (k : ℝ) (hu : 0 ≤ u) : deriv (profile k) u ≤ -profile k u := by
  have l : profile k =ᶠ[𝓝 u] fun s => exp (-s) * smoothTransition (k+1-s) := by
    filter_upwards [lt_mem_nhds (by linarith : -1/2 < u)] with s hs
    rw [profile,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2+2*s),one_mul]
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have j := ((hasDerivAt_id' u).neg.exp).mul
    (((c.differentiable (by simp) _).hasDerivAt).comp u
      ((hasDerivAt_id' u).const_sub (k+1)))
  rw [l.eq_of_nhds,l.deriv_eq]
  refine le_trans (le_of_eq j.deriv) ?_
  simp only [Function.comp_apply,Pi.neg_apply]
  linarith [mul_nonneg (exp_pos (-u)).le
    (smoothTransition.monotone.deriv_nonneg (x:=k+1-u))]

theorem probe_deriv (k σ η v : ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (probe k σ η) x (1,v) =
      deriv beta x.2 * v * profile k (age σ η x) +
      beta x.2 * (deriv (profile k) (age σ η x) * ((1-σ*v)/η)) := by
  let z (t : ℝ) := x + t • ((1,v):ℝ × ℝ)
  have zp : z 0 = x := by simp [z]
  have dz : HasDerivAt z (1,v) 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const ((1,v):ℝ × ℝ)).const_add x)
  have d := ((probe_smooth k σ η).differentiable
    (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 dz
  have da : HasDerivAt (fun t => (z t).1) 1 0 := dz.fst
  have db : HasDerivAt (fun t => (z t).2) v 0 := dz.snd
  have m : HasDerivAt (age σ η ∘ z) ((1-σ*v)/η) 0 :=
    (da.sub (db.const_mul σ)).div_const η
  have a := d.unique ((((beta_smooth.differentiable (by simp) _).hasDerivAt.comp 0 db)).mul
    ((((profile_smooth k).differentiable (by simp) _).hasDerivAt.comp 0 m)))
  simp only [Function.comp_apply,zp] at a
  exact a

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
