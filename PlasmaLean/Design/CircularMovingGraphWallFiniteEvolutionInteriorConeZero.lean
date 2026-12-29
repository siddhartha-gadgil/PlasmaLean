/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeTime

/-! # A local energy inequality with vanishing exterior flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

variable {K : Set Space} {t T c L R ε : ℝ} {a x : Space}
    {E : ℝ → Space → ℝ} {V : ℝ → Space → Space}

/-- On a fixed compact section a flux vanishing on the exterior has
zero integrated divergence. -/
theorem integrated_bound (k : IsCompact K)
    (e : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry E) (t,x))
    (v : ContDiff ℝ 1 (V t)) (z : EqOn (V t) 0 Kᶜ)
    (h : ∀ x ∈ K, dt E t x + fieldDiv (V t) x ≤ L * E t x) :
    (∫ x in K, dt E t x) ≤ L * ∫ x in K, E t x := by
  have q : IntegrableOn (fieldDiv (V t)) K :=
    (continuous_fieldDiv v).continuousOn.integrableOn_compact k
  have i : IntegrableOn (E t) K :=
    (section_cont fun x hx => (e x hx).continuousAt).integrableOn_compact k
  have r := (integral_rate k e).1
  have b := setIntegral_mono_on (r.add q) (i.const_mul L) k.measurableSet h
  simp only [Pi.add_apply] at b
  rw [integral_add r q,integral_const_mul,
    Rest.zero_div k.closure k.measurableSet v (HasCompactSupport.intro k z) z,
    add_zero] at b
  exact b

/-- Grönwall on a compact section. This argument also works for
irregular sections because the flux has an ambient C¹ zero extension. -/
theorem vanishing (k : IsCompact K) (zero : EqOn (E 0) 0 K)
    (e : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry E) (t,x))
    (v : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (V t))
    (z : ∀ t ∈ Icc 0 T, EqOn (V t) 0 Kᶜ)
    (b : ∀ t ∈ Icc 0 T, ∀ x ∈ K, dt E t x + fieldDiv (V t) x ≤ L * E t x)
    (c : ∀ t ∈ Icc 0 T, Continuous (E t))
    (r : ∀ t ∈ Icc 0 T, EqOn (E t) 0 Kᶜ)
    (p : ∀ t ∈ Icc 0 T, ∀ x ∈ K, 0 ≤ E t x)
    (ht : t ∈ Icc 0 T) (x : Space) : E t x = 0 := by
  let G (s : ℝ) := ∫ x in K, E s x
  let g (s : ℝ) := ∫ x in K, dt E s x
  have d (s) (hs : s ∈ Icc 0 T) : HasDerivAt G (g s) s :=
    (integral_rate k (e s hs)).2
  have h : G 0 ≤ 0 := by
    dsimp [G]
    rw [setIntegral_congr_fun k.measurableSet zero]
    simp
  have j : G t ≤ 0 := by
    rw [← gronwallBound_ε0_δ0 L (t-0)]
    refine le_gronwallBound_of_liminf_deriv_right_le
      (fun s hs => (d s hs).continuousAt.continuousWithinAt) (f' := g)
      (fun s hs _ a => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt.liminf_right_slope_le a)
      h ?_ _ ht
    intro s hs
    have m := Ico_subset_Icc_self hs
    rw [add_zero]
    exact integrated_bound k (e s m) (v s m) (z s m) (b s m)
  have q : 0 ≤ E t := by
    intro y
    by_cases l : y ∈ K
    · exact p _ ht y l
    exact le_of_eq (r _ ht l).symm
  have i := (c t ht).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.intro k (r t ht))
  by_contra ne
  apply j.not_gt
  rw [show G t = ∫ x, E t x from setIntegral_eq_integral_of_forall_compl_eq_zero (r t ht)]
  exact integral_pos_of_integrable_nonneg_ne_zero (c t ht) i q ne

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
