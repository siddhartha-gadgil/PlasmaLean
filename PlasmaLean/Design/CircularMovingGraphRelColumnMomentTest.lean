/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetSource
public import PlasmaLean.Design.CircularMovingGraphRelColumnMoment

/-! # Prescribed field solutions on a common compact support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse

def Supported (T : ℝ) (f : ℝ → Total) : Prop :=
  ∃ C : Set (ℝ × Point), IsCompact C ∧ ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν,
    (t,z.1,z.2.2) ∉ C → f t z = 0

theorem Supported.integrable {T : ℝ} {f : ℝ → Total} (s : Supported T f)
    (cf : Continuous f) {φ : Weight} (c : ∀ i, Continuous (φ i))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun v => Pulse.moment φ v (f v)) volume 0 t := by
  obtain ⟨C,cp,s⟩ := s
  obtain ⟨L,b⟩ := cp.exists_bound_of_continuousOn continuous_id.continuousOn
  let χ : ContDiffBump (0 : ℝ × Point) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let ψ : Weight := fun i y => χ y * φ i y
  have w : Pulse.Test ψ := ⟨fun i => χ.continuous.mul (c i),fun _ => χ.hasCompactSupport.mul_right⟩
  apply ContinuousOn.intervalIntegrable
  apply (w.continuous_moment cf).continuousOn.congr
  intro v hv
  rw [uIcc_of_le ht.1] at hv
  apply integral_congr_ae
  filter_upwards [s v ⟨hv.1,hv.2.trans ht.2⟩] with z hz
  by_cases j : (v,z.1,z.2.2) ∈ C
  · have l : (v,z.1,z.2.2) ∈ closedBall 0 χ.rIn := by
      rw [mem_closedBall,dist_zero_right]
      exact ((b _ j).trans (le_abs_self L)).trans (lt_add_one _).le
    simp [eval,ψ,χ.one_of_mem_closedBall l]
  simp [hz j]

variable {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {x₀ : Total} {f : ℝ → Total}
    (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)

include r

theorem compact_identity {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (s : ∀ i, HasCompactSupport (φ i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Pulse.moment φ t (f t) = Pulse.moment φ 0 x₀ + ∫ v in (0:ℝ)..t,
      Pulse.moment φ v (a.net h δ v (f v)) +
        Pulse.moment (stream m q D H φ) v (f v) := by
  have w : Pulse.Test φ := ⟨fun i => (c i).continuous,s⟩
  have j := stream_test m q D H c s pm
  have id := weak_identity m q pm D H (gain a h δ) r ht
    w.reg j.reg (test_derivative m q pm D H c s)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← intervalIntegral.integral_ofReal,← w.probe_eq,← w.probe_eq,id]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [Complex.ofReal_add,← w.probe_eq,← j.probe_eq,Source.net,map_sub,map_smul]
  abel

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
