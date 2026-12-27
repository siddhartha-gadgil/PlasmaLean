/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipIntegral
public import PlasmaLean.Design.CircularMovingGraphWallTaylor

/-! # The second-order energy correction for a time-dependent plasma slide -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

variable {V B U : Space → Space} {h : Space → ℝ} {D Ω : Set Space} {γ : ℝ}

variable {u : ℝ → Space → Space} {m : ℝ → Space → ℝ} {s : ℝ}

/-- Uniform positivity of both the common Jacobian and the relative
mass factor on a short, two-sided time interval. -/
theorem slip_positive (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (ps : 0 < s) (cm : ContinuousOn (Function.uncurry m) (closedBall 0 s ×ˢ closure D)) :
    ∃ a : ℝ, 0 < a ∧ closedBall (0 : ℝ) a ⊆ closedBall 0 s ∧
      (∀ r ∈ closedBall (0 : ℝ) a, ∀ x ∈ closure D, 0 < pathJac V r x) ∧
      (∀ r ∈ closedBall (0 : ℝ) a, ∀ x ∈ closure D, 0 < 1 + r * m r x) := by
  obtain ⟨t, pt, pj⟩ := pathJac_pos cv cp
  obtain ⟨M, bd⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn cm
  have ev : ∀ᶠ r : ℝ in 𝓝 0, |r| * M < 1 := by
    have c : Continuous (fun r : ℝ => |r| * M) := by fun_prop
    exact (c.tendsto 0).eventually (gt_mem_nhds (by simp))
  obtain ⟨a, pa, ha⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds (0 : ℝ) ps) (inter_mem (closedBall_mem_nhds 0 pt) ev))
  refine ⟨a, pa, fun _ hr => (ha hr).1, fun r hr => pj r (ha hr).2.1, ?_⟩
  intro r hr x hx
  have b : |m r x| ≤ M := bd (r, x) ⟨(ha hr).1, hx⟩
  have lt : |r * m r x| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (abs_nonneg _)) (ha hr).2.2
  linarith [(abs_lt.mp lt).1]

/-- Restrict a continuous family of fields to a single time. -/
private theorem slip_slice {E : Type*} [TopologicalSpace E] {S : Set ℝ} {r : ℝ}
    {g : ℝ → Space → E} (c : ContinuousOn (Function.uncurry g) (S ×ˢ D)) (hr : r ∈ S) :
    ContinuousOn (g r) D :=
  c.comp ((continuous_const (y := r)).prodMk continuous_id).continuousOn (fun _ hx => ⟨hr, hx⟩)

/-- The conserving field and mass changes may have any continuous rates
on a cylinder around r = 0. Only the values of the rates at zero enter
the quadratic coefficient, even for nonlinear paths. -/
theorem slip_limit (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (md : MeasurableSet D) (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (ps : 0 < s) (cu : ContinuousOn (Function.uncurry u) (closedBall 0 s ×ˢ closure D))
    (cm : ContinuousOn (Function.uncurry m) (closedBall 0 s ×ˢ closure D))
    (p : ℝ) (hg : 1 < γ)
    (ub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x, u r x⟫) = 0)
    (mass : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, m r x) = 0)
    (ug : (∫ x in D, ⟪u 0 x, gradient (fun y => ⟪B y, V y⟫) x⟫) = 0) :
    Tendsto (fun r => ((∫ x in D, slipMaterial V B (u r) (m r) p γ r x) -
      (∫ x in D, material V B p γ r x)) / r ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ x in D, ‖u 0 x‖ ^ 2 + 2 * ⟪u 0 x, frozen V B x⟫) +
        γ * p * (∫ x in D, m 0 x ^ 2 - 2 * m 0 x * fieldDiv V x))) := by
  obtain ⟨a, pa, ha, pj, pm⟩ := slip_positive cv cp ps cm
  let R := fun r => slipRemainder V B (u r) (m r) p γ r
  have c := cb.continuousOn.mono sub
  have cr : ContinuousOn (Function.uncurry R) (closedBall 0 a ×ˢ closure D) :=
    slipRemainder_cont cv c (cu.mono (prod_mono_left ha)) (cm.mono (prod_mono_left ha))
      p hg pj pm
  have z : (0 : ℝ) ∈ closedBall (0 : ℝ) s := mem_closedBall_self ps.le
  have e := slipRemainder_integral_zero cv cp md op sub cb curl div
    (slip_slice cu z) (slip_slice cm z) p γ ug
  rw [← e]
  refine ((compact_limit cp md pa cr).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [ub, mass, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℝ) pa)] with r hb hm nr hr
  exact (slip_divided cv cp md c (slip_slice cu (ha hr)) (slip_slice cm (ha hr)) p hg
    nr (pj r hr) (pm r hr) (slip_slice (g := R) cr hr) hb hm).symm

/-- Linear relative changes require only continuity in space. -/
theorem slip_linear_limit (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (md : MeasurableSet D) (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (cu : ContinuousOn U (closure D)) (ch : ContinuousOn h (closure D))
    (p : ℝ) (hg : 1 < γ) (ub : (∫ x in D, ⟪B x, U x⟫) = 0) (mass : (∫ x in D, h x) = 0)
    (ug : (∫ x in D, ⟪U x, gradient (fun y => ⟪B y, V y⟫) x⟫) = 0) :
    Tendsto (fun r => ((∫ x in D, slipMaterial V B U h p γ r x) -
      (∫ x in D, material V B p γ r x)) / r ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ x in D, ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) +
        γ * p * (∫ x in D, h x ^ 2 - 2 * h x * fieldDiv V x))) :=
  slip_limit (u := fun _ => U) (m := fun _ => h) cv cp md op sub cb curl div one_pos
    (cu.comp continuous_snd.continuousOn (fun _ hx => hx.2))
    (ch.comp continuous_snd.continuousOn (fun _ hx => hx.2))
    p hg (Eventually.of_forall (fun _ => ub)) (Eventually.of_forall (fun _ => mass)) ug

/-- Expansion of the full material energy. The common first variation
is unchanged. The corrected compressibility term is a square. -/
theorem slip_material_limit (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (md : MeasurableSet D) (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (ps : 0 < s) (cu : ContinuousOn (Function.uncurry u) (closedBall 0 s ×ˢ closure D))
    (cm : ContinuousOn (Function.uncurry m) (closedBall 0 s ×ˢ closure D))
    (p : ℝ) (hg : 1 < γ)
    (ub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x, u r x⟫) = 0)
    (mass : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, m r x) = 0)
    (ug : (∫ x in D, ⟪u 0 x, gradient (fun y => ⟪B y, V y⟫) x⟫) = 0) :
    Tendsto (fun r => ((∫ x in D, slipMaterial V B (u r) (m r) p γ r x) -
      (∫ x in D, material V B p γ 0 x) - 2 * r * (∫ x in D, first V B p x)) / r ^ 2)
      (𝓝[≠] 0) (𝓝 ((∫ x in D, second V B p x) +
        (∫ x in D, ‖u 0 x‖ ^ 2 + 2 * ⟪u 0 x, frozen V B x⟫) +
        γ * p * (∫ x in D, (fieldDiv V x - m 0 x) ^ 2))) := by
  have a := material_limit cv cp md (cb.continuousOn.mono sub) p hg
  have b := slip_limit cv cp md op sub cb curl div ps cu cm p hg ub mass ug
  have cd := (div_smooth cv).continuous.continuousOn (s := closure D)
  have ch := slip_slice cm (mem_closedBall_self ps.le)
  have ci : ContinuousOn (fun x => m 0 x ^ 2 - 2 * m 0 x * fieldDiv V x) (closure D) :=
    (ch.pow 2).sub ((continuousOn_const.mul ch).mul cd)
  have e : (∫ x in D, (fieldDiv V x - m 0 x) ^ 2) =
      (∫ x in D, (fieldDiv V x) ^ 2) +
      (∫ x in D, m 0 x ^ 2 - 2 * m 0 x * fieldDiv V x) := by
    have ip : IntegrableOn (fun x => (fieldDiv V x) ^ 2) D volume :=
      ((cd.pow 2).integrableOn_compact cp).mono_set subset_closure
    rw [← integral_add ip ((ci.integrableOn_compact cp).mono_set subset_closure)]
    refine setIntegral_congr_fun md ?_
    intro x _
    ring
  rw [e, mul_add, ← add_assoc, add_right_comm (∫ x in D, second V B p x), add_assoc]
  apply (a.add b).congr'
  filter_upwards with r
  ring

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
