/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformIdentify
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonBulk

/-! # Cone convergence of aligned representatives from the strong bulk law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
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
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Discrepancy.Comparison.Profile}

variable {Y : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}



theorem aligned_trace {Y : Domain → ℝ} {A₀ ρ M₀ N₀ : ℝ} {J : Set Space}
    (h : ∀ i, Measurable (angle i)) (sg : Sample.Singular L angle)
    (sample : Sample τ f S L C a s par F z g)
    (pt : 0 ≤ T) (pl : 0 ≤ L) (lt : T ≤ S)
    (k : IsCompact D) (mj : MeasurableSet J)
    (cover : ∀ x ∈ J, closedBall x T ⊆ D)
    (hz : ∀ x ∈ J, |c.axial x|+T ≤ R)
    (my : Measurable Y) (by' : ∀ x, |Y x| ≤ B)
    (obs : ∀ᶠ n in atTop, Observed (charges e) masses masses_pos h
       A₀ T ρ M₀ N₀ D (fun i => aligned τ F a z i (ι n))) (i : Fin 6)
    (lim : Flat.Bulk T L D (fun n => diff c Y (aligned τ F a z i (ι n)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 T),
      |discrepancy (cost L (diff c Y (aligned τ F a z i (ι n)))) y| ≤ ε := by
  have sub : zone T D L ≤ Discrepancy.phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet T D ⊆ Pulse.slab S from
      fun _ h => Ioo_subset_Ioo_right lt h.1) le_rfl) le_rfl
  apply uniform c (Y:=fun n j => aligned τ F a z j (ι n)) i pl pt sg k mj cover hz my by'
    (abs_nonneg (s.v.M+B)) obs (fun j => sample.observations.joint i (ι j)) _ lim.lim
  intro j
  filter_upwards [ae_mono sub (sample.observations.box i (ι j))] with y hy
  exact (abs_sub ..).trans ((add_le_add ((abs_of_nonneg hy.1).trans_le hy.2) (by' _)).trans
    (le_abs_self _))

theorem identified {A₀ ρ M₀ N₀ : ℝ} {J : Set Space}
    (h : ∀ i, Measurable (angle i)) (sample : Sample τ f S L C a s par F z g)
    (pt : 0 ≤ T) (pl : 0 ≤ L) (lt : T ≤ S)
    (k : IsCompact D) (mj : MeasurableSet J)
    (cover : ∀ x ∈ J, closedBall x T ⊆ D)
    (hz : ∀ x ∈ J, |c.axial x|+T ≤ R)
    (obs : ∀ᶠ n in atTop, Observed (charges e) masses masses_pos h
       A₀ T ρ M₀ N₀ D (fun i => aligned τ F a z i (ι n))) (i : Fin 6)
    (lim : Flat.Bulk T L D (Rays.Common.diff c r τ F a z i ∘ ι)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 T),
      |discrepancy (cost L ((Rays.Common.diff c r τ F a z i ∘ ι) n)) y| ≤ ε := by
  exact aligned_trace c h r.sing sample pt pl lt k mj cover hz
    (line_meas c r i) (line_bound c r i) obs i lim

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
