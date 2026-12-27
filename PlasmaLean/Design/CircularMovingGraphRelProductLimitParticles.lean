/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitInitial

/-! # The planar launch in weak tests at time zero -/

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

/-- A launch selected by the planar extraction has measurable regions.
This includes origins receding to spatial infinity. -/
theorem initial_sets {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {q w : Space}
    (h : Pattern i o Ψ q w I J) : MeasurableSet I ∧ MeasurableSet J := by
  have m (v : Space) : MeasurableSet (insidePlane v w) :=
    (isOpen_lt continuous_const
      (continuous_const.inner (continuous_const.add continuous_id))).measurableSet
  rcases h with ⟨y,_,rfl,rfl⟩|⟨y,_,rfl,rfl⟩|⟨rfl|rfl,rfl|rfl⟩
  · exact ⟨m _,MeasurableSet.univ⟩
  · exact ⟨MeasurableSet.empty,m _⟩
  all_goals simp

/-- On every bounded spatial patch the half-space launch belongs to L²
over the entire momentum space. -/
theorem initial_particles (X : Rel.Kernel.Zone α κ 1) (Y : Rel.Kernel.Zone α κ 0.9)
    (η : ℝ) (m : MeasurableSet I) (l : MeasurableSet J) (r : ℝ) :
    MemLp (particles X Y η I J) 2 (Species.ν.restrict (ball 0 r ×ˢ univ)) := by
  classical
  have v : Measurable (particles X Y η I J) :=
    Measurable.ite (m.preimage measurable_fst) ((dist_cont X η).measurable.comp measurable_snd)
      (Measurable.ite (l.preimage measurable_fst)
        ((dist_cont Y (η*0.9)).measurable.comp measurable_snd) measurable_const)
  obtain ⟨a,b⟩ := (dist_compact X η).exists_bound_of_continuous (dist_cont X η)
  obtain ⟨d,e⟩ := (dist_compact Y (η*0.9)).exists_bound_of_continuous (dist_cont Y (η*0.9))
  let K := tsupport (distribution X η) ∪ tsupport (distribution Y (η*0.9))
  let U := closedBall (0:Space) r ×ˢ K
  have h : IsCompact U := (isCompact_closedBall ..).prod
    ((dist_compact X η).isCompact.union (dist_compact Y (η*0.9)).isCompact)
  have u := memLp_indicator_const (μ := Species.ν) 2 h.measurableSet.nullMeasurableSet
    (|a|+|d|) (.inr h.measure_lt_top.ne)
  refine (u.restrict _).mono' v.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with y hy
  by_cases i : y.2 ∈ K
  · rw [indicator_of_mem (show y ∈ U from ⟨ball_subset_closedBall hy.1,i⟩)]
    unfold particles
    split
    · exact (b _).trans ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg _)))
    split
    · exact (e _).trans ((le_abs_self d).trans (le_add_of_nonneg_left (abs_nonneg _)))
    exact norm_zero.le.trans (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [indicator_of_notMem (show y ∉ U from fun a => i a.2)]
  have x := image_eq_zero_of_notMem_tsupport (show y.2 ∉ tsupport (distribution X η)
    from fun a => i (Or.inl a))
  have y' := image_eq_zero_of_notMem_tsupport (show y.2 ∉ tsupport (distribution Y (η*0.9))
    from fun a => i (Or.inr a))
  simp [particles,x,y']

/-- Integrability of the limiting initial test over the whole phase space. -/
theorem initial_integrable (h : Test φ) {G : Species.Phase → ℝ}
    (loc : ∀ r, MemLp G 2 (Species.ν.restrict (ball 0 r ×ˢ univ))) :
    Integrable (fun y => G y * eval φ 0 y) Species.ν := by
  obtain ⟨r,o,e⟩ := initial_support h
  have j : IntegrableOn (fun y => G y * eval φ 0 y) (ball 0 r ×ˢ univ) Species.ν :=
    (loc r).integrable_mul (e.restrict _)
  exact j.integrable_of_forall_notMem_eq_zero fun y a => by rw [o y a,mul_zero]

/-- Time-zero term directly from the local particle conclusion of the
dilated extraction. The bound follows from the initial phase box of
each approximating pulse. -/
theorem initial_dilated (h : Test φ) {M : ℝ} (box : ∀ n, Box M (x₀ n))
    (m : MeasurableSet I) (l : MeasurableSet J)
    (lim : ∀ b r, Tendsto (fun n => ∫ y in ball b r ×ˢ univ,
      ‖x₀ (z n) (PlanarCap.shifted (c (z n)) y) - particles X Y η I J y‖^2 ∂Species.ν)
        atTop (𝓝 0)) :
    Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n))) atTop
      (𝓝 (initialMoment φ (particles X Y η I J))) :=
  initial_local h (fun n => initial_square (box (z n)))
    (initial_particles X Y η m l) (lim 0)

/-- Unshifted fixed launches are admissible without a phase box. -/
theorem initial_constant (φ : Weight) (u : Total) (z : ℕ → ℕ) :
    Tendsto (fun n => moment (offsetTest 0 φ) 0 ((fun _ : ℕ => u) (z n))) atTop
      (𝓝 (initialMoment φ u)) := by
  have h : offsetTest 0 φ = φ := by ext i y; simp [offsetTest]
  simp_rw [h]
  exact tendsto_const_nhds

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
