/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceMixed

/-! # A signed estimate for the full nonlinear pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

/-- The data below are obtained from the metered run and its uniform
field ceiling. The actual collision, reaction, and Lorentz terms are retained. -/
structure FlowData (f : ℝ → Space → Cell) (α : Fin 6 → ℝ) where
  d : Calibrated
  par : Parameters
  M : ℝ
  N : ℝ
  D : ℝ
  L : ℝ
  P : ℝ
  ε : ℝ
  J : ℝ
  G : Fin 6 → Average.Spacetime → Space → ℝ
  Z : Total
  U : MaxwellGroup.State
  H : Space → Space
  Y : ℝ → MaxwellGroup.State
  pM : 0 ≤ M
  pN : 0 ≤ N
  pulse : WholePulse d par masses (charges ε) (fun j s => α j / s^3) 10 L P M G Z U H Y
  traces : Every.Traces d par masses (charges ε) (fun j s => α j / s^3) 10 L P M G Z U H Y f
  profiles : Spatial.Profiles d par f M N D
  mh : Measurable H
  ih : IntegrableOn H (ball 0 (P+1))
  mr : ∀ j, Measurable (fun s => α j / s^3)
  sg : Singular L (fun j s => α j / s^3)
  acceleration : ∀ i, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
    Acceleration ε i (fields U H Y s) J

variable (v : FlowData f α)

def readAt (f : ℝ → Space → Cell) (α : Fin 6 → ℝ) (i : Fin 6) (b T z : ℝ) :=
  measured f (trial σ T b z α i) T

include v in
theorem comparison (pα : 0 < α i) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → 0 ≤ t → t ≤ T → T ≤ 10 → T-t ≤ 1 →
      ∀ z : ℝ, |readAt σ f α i b T z -
        measured f (trial σ T b z α i) t| ≤ C * √(T-t) := by
  obtain ⟨C,pC,k⟩ := mixed_bound σ pα v.D v.J
  let B := (PhaseMoment.cap v.D).real univ
  let P₀ := sheetArea R * cost
  have p₀ : 0 ≤ P₀ := mul_nonneg (sheetArea_nonneg _) cost_nonneg
  have b₀ : 0 ≤ B := measureReal_nonneg
  have pM := v.pM
  have pN := v.pN
  refine ⟨B*v.N*P₀ + 2*(B*(v.M*C)*P₀),by positivity,?_⟩
  intro t T b pb pt l hT short z
  obtain ⟨u,j⟩ := trial_regular σ pb pα T z
  obtain ⟨int,ang,eq⟩ := tested v.pulse v.traces pM v.mh v.ih v.mr v.sg u j
  rw [readAt,time_sub (f:=measured f (trial σ T b z α i)) int eq ⟨pt,l.trans hT⟩ ⟨pt.trans l,hT⟩ l]
  apply on_window l short (by positivity)
  have inc : Ioo t T ⊆ Ioc (0:ℝ) 10 :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc pt hT)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inc (v.acceleration i),
    ae_restrict_of_ae_restrict_of_subset inc ang,ae_restrict_mem measurableSet_Ioo] with s a₀ g₀ hs
  have q : T-s ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩
  have m : Measurable (fields v.U v.H v.Y s) :=
    (Lp.stronglyMeasurable _).measurable.prodMk v.mh
  have r := k pb (Ioc_subset_Icc_self (inc hs)) q v.profiles pM m a₀ (v.traces.spatial s) z g₀
  exact (norm_add_le _ _).trans (add_le_add (reactions_bound σ v.profiles pb pα pN _ _ _)
    (r.trans_eq (by unfold B P₀; ring)))


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
