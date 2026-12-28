/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFit

/-! # A good translated path in every sufficiently small spatial ball -/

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

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}

variable {R : ℝ}

theorem shifted_excess (a : Fits D H f (γ 0) A β τ V Z)
    (h : LipschitzWith v γ) (l : v < 1) (b : R ≤ 1) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 τ),
      (∫ y in ball (0:Space) R, ‖D.val s (γ s+y)‖ - β) ≤ ∫ x, Z (s,x) := by
  have i := a.error
  rw [Measure.volume_eq_prod] at i
  filter_upwards [a.approx,ae_restrict_of_ae i.prod_right_ae,ae_restrict_mem measurableSet_Ioc]
    with s hs j st
  let z := γ s-γ 0
  have g := h.dist_le_mul s 0
  rw [Real.dist_eq,sub_zero,abs_of_pos st.1,dist_eq_norm] at g
  have n : ‖z‖ ≤ s := g.trans (mul_le_of_le_one_left st.1.le (by exact_mod_cast l.le))
  have m := measurePreserving_add_left (volume : Measure Space) z
  have ig := m.integrable_comp_of_integrable j
  have c : Continuous (fun y => ‖D.val s (γ s+y)‖-β) :=
    ((D.cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))).norm).sub
      continuous_const
  have o : IntegrableOn (fun y => ‖D.val s (γ s+y)‖-β) (ball (0:Space) R) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← integral_add_left_eq_self (fun y => Z (s,y)) z]
  refine le_trans ?_ (setIntegral_le_integral (s:=ball (0:Space) R) ig
    (ae_of_all _ fun _ => a.pos _))
  apply integral_mono_ae o ig.integrableOn
  filter_upwards [ae_restrict_of_ae (m.quasiMeasurePreserving.ae hs),
    ae_restrict_mem measurableSet_ball] with y u hy
  have b' := u (mem_ball_zero_iff.mpr ((norm_add_le z y).trans_lt
    (by linarith [mem_ball_zero_iff.mp hy,st.1,st.2])))
  have l₀ := (norm_le_norm_sub_add _ _).trans (add_le_add b'.front b'.electric)
  rw [show z+y+γ 0 = γ s+y by unfold z; abel] at l₀
  exact sub_le_iff_le_add.mpr l₀

theorem Fits.neighbor (a : Fits D H f (γ 0) A β τ V Z)
    (h : LipschitzWith v γ) (l : v < 1) (pt : 0 ≤ τ) (b : R ≤ 1)
    (tiny : (∫ z, Z z) < volume.real (ball (0:Space) R)) :
    ∃ y ∈ ball (0:Space) R, PathCap.cost D τ (fun t => γ t+y) ≤ τ*β+1 := by
  let I := Ioc (0:ℝ) τ
  let U := ball (0:Space) R
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let g (s : ℝ) (y : Space) := ‖D.val s (γ s+y)‖ - β
  have e : Integrable (Function.uncurry g) ((volume.restrict I).prod (volume.restrict U)) := by
    have c : Continuous (Function.uncurry g) :=
      ((D.cont.comp (continuous_fst.prodMk ((h.continuous.comp continuous_fst).add
        continuous_snd))).norm).sub continuous_const
    refine Integrable.of_bound c.aestronglyMeasurable (D.bound + ‖β‖) ?_
    filter_upwards with z
    exact (norm_sub_le _ _).trans (add_le_add ((norm_norm _).trans_le (D.size _ _)) le_rfl)
  have i := a.error
  rw [Measure.volume_eq_prod] at i tiny
  rw [integral_prod _ i] at tiny
  have k := (integral_mono_ae e.integral_prod_left i.integral_prod_left.integrableOn
    (shifted_excess a h l b)).trans
      (setIntegral_le_integral i.integral_prod_left (ae_of_all _ fun _ =>
        integral_nonneg (fun _ => a.pos _)))
  erw [integral_integral_swap e] at k
  by_contra! bad
  apply (k.trans_lt tiny).not_ge
  have o : volume.real U = ∫ _ in U, (1:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [o]
  apply setIntegral_mono_on (integrable_const _) e.integral_prod_right measurableSet_ball
  intro y hy
  have c : Continuous (fun t => ‖D.val t (γ t+y)‖) :=
    (D.cont.comp (continuous_id.prodMk (h.continuous.add continuous_const))).norm
  have j := bad y hy
  rw [PathCap.cost,intervalIntegral.integral_of_le pt] at j
  change 1 ≤ ∫ t in Ioc (0:ℝ) τ, ‖D.val t (γ t+y)‖ - β
  rw [integral_sub (c.intervalIntegrable 0 τ).1 (integrable_const _),setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left pt]
  linarith

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
