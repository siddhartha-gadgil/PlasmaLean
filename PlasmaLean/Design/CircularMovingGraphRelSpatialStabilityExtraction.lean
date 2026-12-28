/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAveraged

/-! # Weak L² subsequences at fixed times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability

variable {X : Type} [MeasurableSpace X] {σ : Measure X} {f : ℕ → X → ℝ} {g h : X → ℝ}

/-- Weak L² convergence in scalar form, convenient when the reference
phase and samples have pointwise representatives. -/
def Paired (σ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) :=
  ∀ w, MemLp w 2 σ → Tendsto (fun n => ∫ x, w x * f n x ∂σ) atTop
    (𝓝 (∫ x, w x * g x ∂σ))

theorem Paired.restrict {D : Set X} (wk : Paired σ f g) (m : MeasurableSet D) :
    Paired (σ.restrict D) f g := by
  intro w i
  have a (v : X → ℝ) : (∫ x, D.indicator w x * v x ∂σ) = ∫ x in D, w x * v x ∂σ := by
    rw [← integral_indicator m]
    apply integral_congr_ae
    filter_upwards with x
    by_cases e : x ∈ D <;> simp [e]
  simpa only [a] using wk _ ((memLp_indicator_iff_restrict m.nullMeasurableSet).mpr i)

/-- The same weak interval compactness as for the kinetic trace, with
the subsequence retained for later lower semicontinuity estimates. -/
theorem extract (mh : MemLp h 2 σ) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂σ, f n x ∈ Icc 0 (h x)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : X → ℝ,
      Measurable g ∧ (∀ᵐ x ∂σ, g x ∈ Icc 0 (h x)) ∧ Paired σ (f ∘ z) g := by
  have sf (n) : MemLp (f n) 2 σ := mh.mono' (mf n).aestronglyMeasurable
    ((hf n).mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  have le (n) : (sf n).toLp _ ∈ Icc 0 (mh.toLp _) := by
    rw [mem_Icc,← Lp.coeFn_nonneg,← Lp.coeFn_le]
    constructor
    all_goals
      filter_upwards [(sf n).coeFn_toLp,mh.coeFn_toLp,hf n] with x eq ex b
      first | exact b.1.trans_eq eq.symm | exact eq.trans_le (b.2.trans_eq ex.symm)
  obtain ⟨z,hz,u,hu,tend⟩ := Pulse.weak_interval _ _ le
  refine ⟨z,hz,u,(Lp.stronglyMeasurable u).measurable,?_,?_⟩
  · filter_upwards [(Lp.coeFn_nonneg _).mpr hu.1,(Lp.coeFn_le _ _).mpr hu.2,
      mh.coeFn_toLp] with x e l j
    exact ⟨e,l.trans_eq j⟩
  intro w sw
  have p := tend (sw.toLp _)
  have eq (v : Lp ℝ 2 σ) (q : X → ℝ) (a : ⇑v =ᵐ[σ] q) :
      ⟪sw.toLp _,v⟫ = ∫ x, w x * q x ∂σ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sw.coeFn_toLp,a] with x b e
    simp [b,e,mul_comm]
  simp_rw [fun n => eq _ _ (sf n).coeFn_toLp,eq u _ EventuallyEq.rfl] at p
  exact p

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
