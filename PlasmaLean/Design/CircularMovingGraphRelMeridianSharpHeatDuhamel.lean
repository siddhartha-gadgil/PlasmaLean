/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatLag

/-! # A uniform comparison with the backward Gaussian moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
    {P : ℝ}

/-- For one species with a strictly positive inverse-cube coefficient
the error over a lag s is O(√s), with no dependence on the final width,
center, offset or dilation. This uses the full nonlinear kinetic identity
and the actual fields of the run. -/
theorem comparison (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (D J : ℝ) :
    ∃ C ≥ (0:ℝ),
      ∀ {d : Calibrated} {par : Parameters} {f : ℝ → Space → Cell}
        {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
        {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
        {P ε L : ℝ},
      let σ := fun j s => α j / s^3
      WholePulse d par masses (charges ε) σ 10 L P M G Z U H Y →
      Every.Traces d par masses (charges ε) σ 10 L P M G Z U H Y f →
      Spatial.Profiles d par f M N D →
      Measurable H → IntegrableOn H (ball 0 (P+1)) →
      (∀ j, Measurable (σ j)) → Singular L σ →
      (∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), Acceleration ε i (fields U H Y s) J) →
      ∀ {t T b : ℝ}, 0 < b → 0 ≤ t → t ≤ T → T ≤ 10 → T-t ≤ 1 →
      ∀ (z : ℝ) (g : Space),
        let φ := trial pa pr D T b z α g i
        |measured f φ T - measured f φ t| ≤ C * √(T-t) := by
  obtain ⟨C,pC,k⟩ := mixed_bound pa pr pα D J
  let B := (PhaseMoment.cap D).real univ
  let P₀ := sheetArea R * cost
  have p₀ : 0 ≤ P₀ := mul_nonneg (sheetArea_nonneg _) cost_nonneg
  have b₀ : 0 ≤ B := measureReal_nonneg
  refine ⟨B*N*P₀ + 2*(B*(M*C)*P₀),by positivity,?_⟩
  intro d par f G Z U H Y P ε L σ w e v mh ih mr sg acc t T b pb pt l hT short z g φ
  obtain ⟨u,j⟩ := trial_regular pa pr pb pα D T z g
  obtain ⟨int,ang,eq⟩ := tested w e pM mh ih mr sg u j
  rw [time_sub (f:=measured f φ) int eq ⟨pt,l.trans hT⟩ ⟨pt.trans l,hT⟩ l]
  apply on_window l short (by positivity)
  have inc : Ioo t T ⊆ Ioc (0:ℝ) 10 :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc pt hT)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inc acc,
    ae_restrict_of_ae_restrict_of_subset inc ang,ae_restrict_mem measurableSet_Ioo] with s a₀ g₀ hs
  have q : T-s ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩
  have m : Measurable (fields U H Y s) :=
    (Lp.stronglyMeasurable _).measurable.prodMk mh
  have r := k pb (Ioc_subset_Icc_self (inc hs)) q v pM m a₀ (e.spatial s) z g g₀
  exact (norm_add_le _ _).trans (add_le_add (reactions_bound v pa pr pb pα pN _ _ _ _)
    (r.trans_eq (by unfold B P₀; ring)))

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
