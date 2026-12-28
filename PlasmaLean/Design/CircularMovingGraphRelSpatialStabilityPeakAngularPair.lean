/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSingularPair

/-! # Angular diffusion with an arbitrary rate-independent error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


open RelJump

/-- The coefficient of the translation error can depend on the scattering law.
The additive error can be prescribed before that law, with no upper bound on
its inverse-cube rate constants. -/
theorem angular_pair (pm : ∀ i, 0 < m i) (e : Smooth b) (h : ∀ i, Measurable (rate i))
    (sl : Sample.Singular L rate) (C S : ℝ) {d : ℝ} (pd : 0 < d) :
    ∃ W ≥ 0, ∀ {g : Total} {K K' : Space → ℝ} {t s X A : ℝ} {F : Space × ℝ → ℝ}
      {y : Space} {D H : Flight.Field}, Control F X →
      Compared A D H y s g (fun x => F (x,s)) →
      Box C g → (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) →
      TestKernel K → TestKernel K' → (∀ z, K' (z+y) = K z) →
      ∀ {δ : ℝ}, 0 < δ → |t-s| ≤ S → ∀ w : Ray,
      let φ := fun K => moment (rayTest K t w (multiplier m b w)) s ((multi h δ).generator 1 δ g)
      |φ K' - φ K| ≤ d + W * sensor K F ((t-s) • (w:Space)) s := by
  obtain ⟨B,p,bnd⟩ := normal_operator pm e sl
  let U := (ball (0:Space) (L+1)).indicator (fun x => B / ‖x‖^2)
  let E₀ := fun z : Species.Momentum => |S| * U z.2
  have i : Integrable E₀ Species.μ :=
    (((AngleTest.majorant (L+1) B).integrable_indicator measurableSet_ball).comp_snd
      Measure.count).const_mul _
  have m₀ : Measurable E₀ := measurable_const.mul
    (((measurable_const.div (measurable_id.norm.pow_const 2)).indicator
      measurableSet_ball).comp measurable_snd)
  have q (z) : 0 ≤ E₀ z := mul_nonneg (abs_nonneg _)
    (indicator_nonneg (fun _ _ => by positivity) _)
  obtain ⟨W,pw,H₀,j,p₀,cost,split⟩ := split_multiplier i q m₀ C pd
  refine ⟨W,pw,?_⟩
  intro g K K' t s X A F y D H law pair box off v v' eq δ pδ hs w φ
  let V := fun z : Species.Momentum =>
    (t-s) * AngleTest.operator (normal m b z.1 w) z.2 (rate z.1 ‖z.2‖) δ
  have mv : Measurable V := by
    let M := fun z : Species.Momentum => normal m b z.1 w z.2
    have cm : Continuous M := continuous_prod_of_discrete_left.mpr
      fun i => (normal_slot pm e w i).continuous
    exact measurable_const.mul ((((Finset.measurable_sum Finset.univ
      (fun k _ => cm.measurable.comp ((multi h δ).preserves k).measurable)).div
        measurable_const).sub cm.measurable).div measurable_const)
  have bo : ∀ᵐ z ∂Species.μ, z.2 ∈ closedBall 0 L → |V z| ≤ E₀ z := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae a] with z nz l
    have u : z.2 ∈ ball (0:Space) (L+1) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp l).trans_lt (by linarith))
    simp only [V,E₀,U,indicator_of_mem u,abs_mul]
    exact mul_le_mul (hs.trans (le_abs_self _)) (bnd _ w _ l nz δ pδ)
      (abs_nonneg _) (abs_nonneg _)
  have an (K : Space → ℝ) (v : TestKernel K) :
      φ K = ∫ z, g z * (K (z.1-(t-s) • (w:Space)) * V z.2) ∂ν := by
    unfold φ
    rw [(ray_adjoint pm e h v.smooth v.compact off δ t s w).2]
    apply integral_congr_ae
    filter_upwards with z
    unfold V
    ring
  rw [an K v,an K' v']
  exact law.singular_pair pair box off v v' eq i q mv bo j p₀ pw cost split _

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
