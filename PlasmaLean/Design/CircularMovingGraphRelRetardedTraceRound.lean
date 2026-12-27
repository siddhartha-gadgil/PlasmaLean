/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceTent

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v δ h : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {ψ : ℝ → ℝ}

def pairing (x : Space) (T δ : ℝ) (U : Space × ℝ → ℝ) (ψ : ℝ → ℝ) :=
  ∫ q, U q * ψ (q.2 + radius δ x q.1) ∂cylinder x T

theorem pairing_int (j : Integrable U (cylinder x T)) (xδ : ℝ)
    (c : Continuous ψ) (k : HasCompactSupport ψ) :
    Integrable (fun q => U q * ψ (q.2 + radius xδ x q.1)) (cylinder x T) := by
  obtain ⟨M,m⟩ := k.exists_bound_of_continuous c
  have a : Continuous (radius xδ x) := by unfold radius; fun_prop
  exact j.mul_bdd (c.comp (continuous_snd.add (a.comp continuous_fst))).aestronglyMeasurable
    (ae_of_all _ fun _ => m _)

theorem slab_compact (k : HasCompactSupport ψ) (ph : 0 < h) :
    HasCompactSupport (slab h ψ) := by
  obtain ⟨R,b⟩ := k.isCompact.isBounded.subset_closedBall (0:ℝ)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+h))
  intro u hu
  by_contra l
  apply hu
  rw [slab,intervalIntegral.integral_of_le (le_add_of_nonneg_right ph.le),
    setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => 0) (fun t ht => ?_),integral_zero]
  by_contra nt
  have y := mem_closedBall_zero_iff.mp (b (subset_tsupport ψ nt))
  apply l
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at y
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp y,ht.1,ht.2])

theorem Inputs.thin_round (r : Inputs x T v U F 0 G) (ph : 0 < h)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) (pd : 0 < δ) :
    (1-v)*h*pairing x T δ U ψ - (1+v)*pairing x T δ U (slab h ψ) ≤
    h * pairing x T δ (fun q => |G q|) (slab h ψ) := by
  let R := fun q : Space × ℝ => q.2 + radius δ x q.1
  let φ := fun q => tent T h ψ (R q)
  let a := fun q => slab h ψ (R q) - h * ψ (R q)
  let b := fun q => a q • fderiv ℝ (radius δ x) q.1
  have cr : Continuous R := continuous_snd.add ((radius_smooth pd x).continuous.comp continuous_fst)
  have ca : Continuous a :=
    ((slab_cont c h).comp cr).sub (continuous_const.mul (c.comp cr))
  have cb : Continuous b := ca.smul
    (((radius_smooth pd x).continuous_fderiv (by simp)).comp continuous_fst)
  have der (y s) : HasDerivAt (fun t => φ (y,t)) (a (y,s)) s ∧
      HasFDerivAt (fun w => φ (w,s)) (b (y,s)) y := by
    have g := tent_deriv c T h (s + radius δ x y)
    constructor
    · have j := g.comp s ((hasDerivAt_id' s).add_const (radius δ x y))
      rw [mul_one] at j
      exact j
    exact g.comp_hasFDerivAt y (((radius_smooth pd x).differentiable
      (by simp) y).hasFDerivAt.const_add s)
  have f (q) : φ q ∈ Icc 0 (h * slab h ψ (R q)) := tent_bounds c p ph T _
  have j (q) (l : T ≤ R q) : φ q = 0 := le_antisymm
    ((f q).2.trans_eq (by rw [slab_zero z ph l,mul_zero])) (f q).1
  obtain ⟨ji,g⟩ := r.law φ a b der ca cb (fun y s _ => (f (y,s)).1)
    (fun y => j _ (le_add_of_nonneg_right ((norm_nonneg _).trans (radius_ge pd x y))))
    (fun y s hs l => j _ ((l.trans (radius_ge pd x y)).trans (le_add_of_nonneg_left hs.1)))
  simp only [Pi.zero_apply,zero_mul,integral_zero,zero_add] at g
  have i := pairing_int r.mass δ c k
  have l := pairing_int r.mass δ (slab_cont c h) (slab_compact k ph)
  unfold pairing
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (i.const_mul _) (l.const_mul _)]
  refine le_trans (integral_mono_ae ((i.const_mul _).sub (l.const_mul _)) ji ?_) (g.trans ?_)
  · filter_upwards [r.speed] with q hq
    let B := fderiv ℝ (radius δ x) q.1
    have vq : |B (F q)| ≤ v*U q := by
      rw [← Real.norm_eq_abs]
      exact (B.le_of_opNorm_le (radius_slope pd x q.1) _).trans (by simpa using hq)
    change (1-v)*h*(U q * ψ (R q)) - (1+v)*(U q * slab h ψ (R q)) ≤
      -(U q * a q + a q * B (F q))
    unfold a
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp vq).2 (slab_nonneg p ph.le (R q)),
      mul_le_mul_of_nonneg_left (abs_le.mp vq).1 (mul_nonneg ph.le (p (R q)))]
  have w := (pairing_int r.error.abs δ (slab_cont c h) (slab_compact k ph)).const_mul h
  by_cases m : Integrable (fun q => G q * φ q) (cylinder x T)
  · apply integral_mono m w
    intro q
    exact (mul_le_mul (le_abs_self _) (f q).2 (f q).1 (abs_nonneg _)).trans_eq (by
      change _ = h*(|G q| * slab h ψ (R q)); ring)
  rw [integral_undef m]
  exact integral_nonneg fun q => mul_nonneg ph.le (mul_nonneg (abs_nonneg _) (slab_nonneg p ph.le _))

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
