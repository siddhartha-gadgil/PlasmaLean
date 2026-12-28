/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallThermal

/-! # Nonempty source and receiver in the measured pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

open PlasmaLean.Contract

/-- Any volume source concentrated on D comes almost everywhere from
the support of the restriction, even for an arbitrary representative. -/
theorem origin_of_activity {D : Set Space} {f : Space → ℝ} (k : ∀ z, f z ≠ 0 → z ∈ D) :
    ∀ᵐ z ∂volume, f z ≠ 0 → z ∈ (volume.restrict D).support := by
  have h := Measure.measure_compl_support (μ := volume.restrict D)
  rw [Measure.restrict_apply Measure.isOpen_compl_support.measurableSet] at h
  apply ae_iff.mpr
  refine measure_mono_null (fun z hz => ?_) h
  exact ⟨fun e => hz (fun _ => e),k z (by by_contra a; exact hz (fun u => (u a).elim))⟩

/-- A nonzero local fusion power is a carrier origin, up to null sets. -/
theorem MeteredRun.release_origin (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (t : ℝ) : ∀ᵐ z ∂volume, r.input.powers.release t z ≠ 0 → z ∈ r.origins t :=
  origin_of_activity fun _ e => Or.inr (Or.inl e)

/-- The measured gain forces nonempty support during the pulse. -/
theorem PulsePlan.Readings.active {B : Set Space} {lo hi : ℝ}
    {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ}
    {h : PulseHistory 10} (k : p.Readings r h) :
    ∃ t ∈ Ioc (0:ℝ) 10, (r.origins t).Nonempty := by
  by_contra! b
  have z : h.fusion.total 10 = 0 := by
    rw [PulseRate.total,intervalIntegral.integral_of_le (by norm_num)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (h.volume 1).fusion.rate t = 0
    rw [k.passed.recorded.fusion 1 (by simp) t (Ioc_subset_Icc_self ht)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (r.release_origin t)] with w hw
    change r.input.powers.release t w = 0
    by_contra a
    exact Set.not_nonempty_iff_eq_empty.mpr (b t ht) ⟨w,hw a⟩
  have m := k.margins
  exact ((mul_pos (mul_pos (by norm_num) (show 0 < Fusion.keV by norm_num [Fusion.keV]))
    m.positive).trans_le m.release).ne' z

/-- The physical vessel has a nonempty boundary at every positive scale. -/
theorem WallData.receiver (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) (pl : 0 < Λ) :
    (frontier (Dilation.back (SI.light*Λ) ⁻¹' W)).Nonempty := by
  have n := (mul_pos light_pos pl).ne'
  have m : Function.Surjective (Dilation.back (SI.light*Λ)) :=
    fun z => ⟨(SI.light*Λ) • z, inv_smul_smul₀ n z⟩
  apply nonempty_frontier_iff.mpr
  refine ⟨Set.Nonempty.preimage (show W.Nonempty from ⟨_,wall.gap (subset_closure
    (v.dom.nested wall.pressure.2.1))⟩) m,?_⟩
  intro eq
  have a : W = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨w,rfl⟩ := m z
    exact (show w ∈ Dilation.back _ ⁻¹' W by rw [eq]; trivial)
  exact wall.wall.cp.ne_univ (by rw [a,closure_univ])

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
