/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

variable {u v w z : State}

theorem Graph.skew_pair (a : Graph u v) (b : Graph w z) :
    inner ℂ v w + inner ℂ u z = 0 := by
  rw [← fourier.inner_map_map v w,← fourier.inner_map_map u z,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [a,b] with ξ h k
  rw [h,k,skew]
  rfl

theorem Graph.evolve (a : Graph u v) (r : ℝ) : Graph (free r u) (free r v) := by
  unfold Graph
  rw [free_spec,free_spec]
  filter_upwards [a,act_ae r (fourier u),act_ae r (fourier v)] with ξ h j k
  rw [j,k,h]
  exact (mode_right ξ (fourier u ξ) r).unique (mode_deriv _ _ _)

theorem loc_symbol (u : State) :
    LocallyIntegrable (fun ξ => symbol ξ (u ξ)) volume := by
  have l := ((Lp.memLp u).norm.locallyIntegrable (by norm_num)).continuous_mul symbol_cont.norm
  exact l.mono (act_meas _ symbol_cont u) (ae_of_all _ fun ξ =>
    ((symbol ξ).le_opNorm _).trans (le_abs_self _))

theorem graph_of_tests (h : ∀ φ : Test, inner ℂ (φ.toLp 2 volume) v +
    inner ℂ ((curls φ).toLp 2 volume) u = 0) : Graph u v := by
  let F (ξ : Space) := fourier v ξ - symbol ξ (fourier u ξ)
  have l : LocallyIntegrable F volume :=
    ((Lp.memLp (fourier v)).locallyIntegrable (by norm_num)).sub (loc_symbol _)
  have e (a : Fiber) : ∀ᵐ ξ, inner ℂ a (F ξ) = 0 := by
    have i : LocallyIntegrable (fun ξ => inner ℂ a (F ξ)) volume := by
      have m := (l.mono (l.aestronglyMeasurable.norm)
        (ae_of_all _ fun ξ => (Real.norm_of_nonneg (norm_nonneg _)).le)).continuous_mul
          (continuous_const (y:=‖a‖))
      exact m.mono ((innerSL ℂ a).continuous.comp_aestronglyMeasurable l.aestronglyMeasurable)
        (ae_of_all _ fun ξ => (norm_inner_le_norm _ _).trans (le_abs_self _))
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero i
    intro g cg kg
    let ψ : Test := (show HasCompactSupport (fun ξ => g ξ • a) from kg.smul_right).toSchwartzMap (cg.smul contDiff_const)
    let φ := 𝓕⁻ ψ
    have p := h φ
    rw [← fourier.inner_map_map,← fourier.inner_map_map _ u,
      L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at p
    refine Eq.trans (integral_congr_ae ?_) p
    have j : ∀ᵐ ξ, fourier (φ.toLp 2 volume) ξ = g ξ • a := by
      change ∀ᵐ ξ, (𝓕 (φ.toLp 2 volume) : State) ξ = _
      rw [SchwartzMap.toLp_fourier_eq, show 𝓕 φ = ψ by simp [φ]]
      exact ψ.coeFn_toLp (p:=2) (by norm_num) volume
    filter_upwards [j,schwartz_graph φ] with ξ k r
    rw [r,k,← neg_eq_of_add_eq_zero_left (skew _ _ _)]
    unfold F
    rw [inner_sub_right,← Complex.coe_smul (g ξ) a,inner_smul_left,inner_smul_left]
    simp [Complex.real_smul,sub_eq_add_neg]
  have d := ae_all_iff.mpr (fun j : Fin 6 => e (EuclideanSpace.single j 1))
  filter_upwards [d] with ξ b
  apply sub_eq_zero.mp
  change F ξ = 0
  ext j
  simpa using b j

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
