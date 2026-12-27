/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumWeak
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierInterfaces

/-! # Weak extraction for angular derivatives on compact annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω}

theorem extract (u : ℕ → Ω → ℝ) (m : ∀ n, Measurable (u n)) {C : ℝ}
    (b : ∀ᶠ n in atTop, Integrable (fun z => (u n z)^2) σ ∧ (∫ z, (u n z)^2 ∂σ) ≤ C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ f : Ω → ℝ, Measurable f ∧ MemLp f 2 σ ∧
      ∀ w : Ω → ℝ, MemLp w 2 σ →
        Tendsto (fun n => ∫ x, w x * u (z n) x ∂σ) atTop (𝓝 (∫ x, w x * f x ∂σ)) := by
  obtain ⟨N,l⟩ := eventually_atTop.mp b
  let s := fun n : ℕ => N + n
  have a (n) : MemLp (u (s n)) 2 σ :=
    (memLp_two_iff_integrable_sq (m _).aestronglyMeasurable).mpr
      (l (s n) (Nat.le_add_right _ _)).1
  have eq {w : Ω → ℝ} (hw : MemLp w 2 σ) (v : Lp ℝ 2 σ) (g : Ω → ℝ) (h : ⇑v =ᵐ[σ] g) :
      ⟪hw.toLp _,v⟫ = ∫ x, w x * g x ∂σ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp,h] with x b e
    simp [b,e,mul_comm]
  let U := fun n => (a n).toLp _
  have j (n) : U n ∈ closedBall 0 (√C) := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _)
      ((integral_nonneg fun x => sq_nonneg _).trans (l N le_rfl).2),
      ← real_inner_self_eq_norm_sq,eq (a n) _ _ (a n).coeFn_toLp]
    simpa only [sq] using (l (s n) (Nat.le_add_right _ _)).2
  have cp := TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜:=ℝ))
    (isClosed_closedBall (x:=(0 : Lp ℝ 2 σ)) (ε:=√C)) (convex_closedBall _ _) isBounded_closedBall
  obtain ⟨_,⟨f,hf,rfl⟩,z,hz,e⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact cp
    (x:=fun n => toWeakSpace ℝ _ (U n)) (fun n => mem_image_of_mem _ (j n))
  refine ⟨s ∘ z,fun _ _ h => Nat.add_lt_add_left (hz h) N,f,(Lp.stronglyMeasurable f).measurable,
    Lp.memLp f,fun w hw => ?_⟩
  have r := ((LinearMap.IsWeak.continuous_eval (WeakBilin.pairing
    (topDualPairing ℝ (Lp ℝ 2 σ)).flip) (innerSL ℝ (hw.toLp _))).tendsto _).comp e
  change Tendsto (fun n => ⟪hw.toLp _,U (z n)⟫) atTop (𝓝 ⟪hw.toLp _,f⟫) at r
  simp_rw [fun n => eq hw (U n) _ (a n).coeFn_toLp,eq hw f _ EventuallyEq.rfl] at r
  exact r

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
