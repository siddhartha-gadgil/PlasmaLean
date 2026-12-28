/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationSources
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSystem

/-! # Uniform count and power bounds for every SI device size -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

/-- The same ceiling works for any fields and solutions with these phase
caps. Neither the device size nor the selected pulse enters the bound. -/
def ceiling (P : Parameters) (M N K e D : ℝ) :=
  max (10^20:ℝ) (max
    (∑ i : Fin 4, 10^20 * Spatial.ceiling M N K e i.castSucc.castSucc *
      (PhaseMoment.cap D).real univ)
    (max (10^20 * Fusion.fusionEnergy * P.rate) (10^20 * Fusion.keV * 105000)))

variable {M N K e D L : ℝ} {P : Parameters} {u : ℝ → Space → Cell}
  {b : Calibrated} {W : Set Space} {s : SI.System W}

theorem uniform (b : Calibrated) (a : Cells P M L u)
    (hr : ∀ i, (s.u i).R = D)
    (hc : ∀ i, (s.u i).M = 10^20 * Spatial.ceiling M N K e i.castSucc.castSucc) :
    s.Uniform (powers b P u) (ceiling P M N K e D) := by
  unfold ceiling
  refine ⟨le_max_left _ _,le_max_of_le_right (le_max_of_le_left ?_),?_,?_⟩
  · unfold SI.System.maxCount GraphMetric.Cuts.Capped.numberBound
    simp_rw [hr,hc]
    exact le_rfl
  · intro t _ x
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_left
    obtain ⟨p,q⟩ := event_bound b (a.si.packed t x)
    have c : (0:ℝ) ≤ 10^20 * Fusion.fusionEnergy := by norm_num [Fusion.fusionEnergy,Fusion.keV]
    exact (Real.norm_of_nonneg (mul_nonneg c p)).trans_le (mul_le_mul_of_nonneg_left q c)
  intro t _ x
  apply le_max_of_le_right
  apply le_max_of_le_right
  apply le_max_of_le_right
  obtain ⟨p,q⟩ := (deposit_meter b a.nonneg).bound _ (a.si.packed t x)
  have c : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  exact (Real.norm_of_nonneg (mul_nonneg c p)).trans_le (mul_le_mul_of_nonneg_left q c)

open Spatial

theorem spatial {ε R : ℝ} {U : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    {H : Space → Space} {rate : Fin 6 → ℝ → ℝ} {g : Fin 6 → Average.Spacetime → Space → ℝ}
    {G : Total} (d : Observed W U H J K) (f : Profiles b P u M N D)
    (pd : 0 < D) (sg : Sample.Singular D rate)
    (r : Every.Traces b P masses (charges (chargeUnit ε)) rate 10 L R M g G U H J u)
    (p : 0 ≤ M) :
    let s := system d f pd sg r
    s.Sources (powers b P u) ∧ s.Uniform (powers b P u) (ceiling P M N K (chargeUnit ε) D) := by
  have h := cells_of_traces p r
  exact ⟨sources (Spatial.thermal d f pd sg r) h,uniform b h
    (slot_R d f pd sg r) (slot_M d f pd sg r)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
