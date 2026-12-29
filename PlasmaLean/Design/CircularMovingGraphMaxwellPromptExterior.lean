/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptEnergy
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen

/-! # The launch disturbance vanishes beyond a fixed ball for small times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {U : State} {R : ℝ}

theorem patch_equality {x : Space} (p : WaveZone.Stationary U x 2) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : ∀ᵐ y, y ∈ ball x 1 → free t U y = U y := by
  have c := p.free_eq (le_refl 2) ht.1.le
  filter_upwards [localized x (2-t) (free t U),localized x (2-t) U] with y i j hy
  have k : y ∈ ball x (2-t) := ball_subset_ball (by linarith [ht.2]) hy
  change localize x (2-t) (free t U) y = _ at i
  change localize x (2-t) U y = _ at j
  rw [show localize x (2-t) (free t U) = localize x (2-t) U from c,indicator_of_mem k] at i
  rw [indicator_of_mem k] at j
  exact i.symm.trans j

theorem outside (p : ∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary U x 2)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ y, R ≤ ‖y‖ → free t U y = U y := by
  let S := {x : Space | R ≤ ‖x‖}
  have cp : IsLindelof S := (isClosed_le continuous_const continuous_norm).isLindelof
  obtain ⟨K,a,b⟩ := cp.elim_countable_subcover (fun x : S => ball x.1 1)
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self one_pos⟩)
  have z : ∀ᵐ y, ∀ x ∈ K, y ∈ ball x.1 1 → free t U y = U y :=
    (ae_ball_iff a).mpr fun x _ => patch_equality (p _ x.2) ht
  filter_upwards [z] with y hy h
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (b h)
  exact hy x hx hxy

theorem truncated {W : State} (p : ∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary U x 2)
    (e : ∀ᵐ x, ‖x‖ ≤ R → U x = W x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), inner ℂ (U - free t U) U = inner ℂ (U - free t U) W := by
  filter_upwards [short_time] with t ht
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outside p ht,e,Lp.coeFn_sub U (free t U)] with x a b j
  rcases le_total ‖x‖ R with l|l
  · rw [b l]
  rw [j,Pi.sub_apply,a l,sub_self,inner_zero_left,inner_zero_left]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
