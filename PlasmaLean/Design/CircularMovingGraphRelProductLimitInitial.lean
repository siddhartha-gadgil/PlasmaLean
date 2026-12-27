/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCollision
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases

/-! # Time-zero tests of a local phase-space limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

open GraphMetric GraphMetric.PlanarCap

variable {φ : Weight} {x₀ : ℕ → Total} {c : ℕ → Space} {z : ℕ → ℕ}
    {α : Rel.Kernel.Preparation} {κ η : ℝ}
    {X : Rel.Kernel.Zone α κ 1} {Y : Rel.Kernel.Zone α κ 0.9}
    {I J : Set Space}

/-- The phase pairing used at time zero. An unbounded spatial launch, as on
a limiting half-space, is allowed here. -/
def initialMoment (φ : Weight) (v : Species.Phase → ℝ) : ℝ :=
  ∫ y, v y * eval φ 0 y ∂Species.ν

theorem initial_move (φ : Weight) (a : Space) (u : Total) :
    moment (offsetTest a φ) 0 u = initialMoment φ (u ∘ PlanarCap.shifted a) := by
  have e : MeasurableEmbedding (PlanarCap.shifted a) :=
    (MeasurableEquiv.addLeft a).measurableEmbedding.prodMap MeasurableEmbedding.id
  unfold moment initialMoment
  rw [← (shift_mp a).integral_comp e]
  apply integral_congr_ae
  filter_upwards with y
  simp [eval,offsetTest,PlanarCap.shifted,add_comm a]

theorem initial_fixed (φ : Weight) {u : Total} {a : Space}
    (eq : ∀ n, x₀ (z n) = u) (e : ∀ n, c (z n) = a) :
    Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n))) atTop
      (𝓝 (initialMoment φ (u ∘ PlanarCap.shifted a))) := by
  simp_rw [eq,e,initial_move]
  exact tendsto_const_nhds

/-- Compact supports projected on the space and momentum variables. -/
theorem initial_support (h : Test φ) :
    ∃ r, (∀ y : Species.Phase, y ∉ ball (0:Space) r ×ˢ univ → eval φ 0 y = 0) ∧
      MemLp (eval φ 0) 2 Species.ν := by
  let K := ⋃ i, tsupport (φ i)
  have cp : IsCompact K := isCompact_iUnion fun i => (h.supp i).isCompact
  obtain ⟨r,b⟩ := (cp.image continuous_snd.fst).isBounded.subset_ball 0
  have s (y : Species.Phase) (l : eval φ 0 y ≠ 0) : ((0:ℝ),y.1,y.2.2) ∈ K :=
    mem_iUnion.mpr ⟨y.2.1,subset_tsupport _ l⟩
  refine ⟨r,fun y l => by_contra fun e => l ⟨b ⟨_,s y e,rfl⟩,mem_univ _⟩,?_⟩
  apply (h.eval_cont 0).memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((cp.image continuous_snd.fst).prod (isCompact_univ.prod (cp.image continuous_snd.snd)))
  intro y e
  exact ⟨⟨_,s y e,rfl⟩,mem_univ _,⟨_,s y e,rfl⟩⟩

theorem initial_square {u : Total} {M : ℝ} (b : Box M u) : MemLp (⇑u) 2 Species.ν := by
  have i := L1.integrable_coeFn u
  apply (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr
  apply (i.mul_const M).mono' (i.aestronglyMeasurable.pow 2)
  filter_upwards [b] with v l
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left l.2 l.1

/-- Local square convergence is enough to test each initial datum, even if
the limiting launch has no global phase-space mass. -/
theorem initial_local (h : Test φ) {G : Species.Phase → ℝ}
    (sq : ∀ n, MemLp (⇑(x₀ (z n))) 2 Species.ν)
    (loc : ∀ r, MemLp G 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (lim : ∀ r, Tendsto (fun n => ∫ y in ball (0:Space) r ×ˢ univ,
      ‖x₀ (z n) (PlanarCap.shifted (c (z n)) y) - G y‖^2 ∂Species.ν) atTop (𝓝 0)) :
    Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n))) atTop
      (𝓝 (initialMoment φ G)) := by
  obtain ⟨r,o,e⟩ := initial_support h
  let U := ball (0:Space) r ×ˢ (univ : Set Species.Momentum)
  let F (n : ℕ) := (⇑(x₀ (z n))) ∘ PlanarCap.shifted (c (z n))
  have v := e.restrict U
  have a (w : Species.Phase → ℝ) :
      initialMoment φ w = ∫ y in U, w y * eval φ 0 y ∂Species.ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y l => by rw [o y l,mul_zero]).symm
  simp_rw [initial_move,a]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have d := (lim r).sqrt.mul_const (Real.sqrt (∫ y in U, ‖eval φ 0 y‖^2 ∂Species.ν))
  rw [Real.sqrt_zero,zero_mul] at d
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) d
  have f := ((sq n).comp_measurePreserving (shift_mp (c (z n)))).restrict U
  have k := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Species.ν.restrict U)
    Real.HolderConjugate.two_two (f := fun y => ‖F n y - G y‖) (g := fun y => ‖eval φ 0 y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa [F] using (f.sub (loc r)).norm) (by simpa using v.norm)
  have fi : Integrable (fun y => F n y * eval φ 0 y) (Species.ν.restrict U) :=
    f.integrable_mul v
  have gi : Integrable (fun y => G y * eval φ 0 y) (Species.ν.restrict U) :=
    (loc r).integrable_mul v
  change ‖(∫ y in U, F n y * eval φ 0 y ∂Species.ν) -
    ∫ y in U, G y * eval φ 0 y ∂Species.ν‖ ≤ _
  rw [← integral_sub fi gi]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← sub_mul,norm_mul]
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,F,Function.comp_apply] using k

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
