/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRigidity

/-! # Strong particle and field comparison on an identified tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

variable {Y : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}

theorem Prefix.identify
    (p : Prefix c r S T C (2*R) (Rotate.physical c D) τ f a s F z ι g Q K δ V U F₀ M)
    (v : Rotate.Tube c r D R K U M m f₁) (q : Wedge.Packet.Discrepancy T L Y m)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      Wedge.Packet.gap f₁ (t,x) = 0 ∧ ∀ i, ∀ᵐ v, m i (t,x,v) = 0) :
    (∀ᵐ x ∂volume.restrict (sectionSet T (Rotate.physical c D)), fieldGap c r U x = 0) ∧
    (Tendsto (fun n => ∫ x in sectionSet T (Rotate.physical c D), fieldGap c r (V n) x)
      atTop (𝓝 0)) ∧
    ∀ i, Tendsto (fun n => ∫ y,
      |centered F a z i (ι n) y.1 y.2 - c.phase r i y.1 y.2|
        ∂zone T (Rotate.physical c D) L) atTop (𝓝 0) := by
  obtain ⟨x,u⟩ := v.zero c r q h
  refine ⟨x,?_,fun i => ?_⟩
  · refine (gap_limit c r p.dynamics.finite p.dynamics.target p.dynamics.conv).congr fun n =>
      integral_congr_ae ?_
    filter_upwards [x] with y hy
    rw [hy,sub_zero,Real.norm_of_nonneg (gap_nonneg c r _ _)]
  let E := Rotate.physical c D
  have k : IsCompact E := p.dynamics.compact
  have ms := (section_meas T k.measurableSet).prod (measurableSet_closedBall (x:=(0:Space)) (ε:=L))
  have e : (phase T L).restrict (sectionSet T E ×ˢ closedBall (0:Space) L) =
      zone T E L := by
    have sub : (sectionSet T E ×ˢ closedBall (0:Space) L) ⊆ Pulse.slab T ×ˢ closedBall (0:Space) L :=
      fun _ a => ⟨a.1.1,a.2⟩
    rw [phase,Average.ν,zone,sectionMeasure,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict ms,inter_eq_left.mpr sub]
  have w := (Weak.prefix p.data p.mono (p.limit i) p.short).localize ms
  rw [e] at w
  let : IsFiniteMeasure (zone T E L) := zone_finite T L k
  have t := w (fun _ => 1) (integrable_const _)
  have n : ∀ᵐ x ∂zone T E L, M i x = 0 := by
    rw [zone,← section_restrict measurableSet_closedBall (closedBall_subset_closedBall p.cap)]
    exact ae_restrict_of_ae (u i)
  simp only [one_mul,integral_eq_zero_of_ae n] at t
  exact t

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
