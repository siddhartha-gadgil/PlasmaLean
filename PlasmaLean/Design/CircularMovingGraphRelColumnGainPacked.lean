/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainChart
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionGate

/-! # Physical fuel cells and translations of the boosted birth density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {P : Parameters} {C L : ℝ} {u : Cell} {out : Outcome}

/-- A fixed cap supplies the mass bound for unsmoothed and smoothed fuels. -/
def ceiling (C L : ℝ) := volume.real (closedBall (0:Space) L) * C

theorem ceiling_nonneg (c : 0 ≤ C) (L : ℝ) : 0 ≤ ceiling C L :=
  mul_nonneg measureReal_nonneg c

def input (u : Cell) (i : Fin 6) (x : Space) := u (i,x)

theorem packed_fuel (a : Kinetic.Packed P C L u) (i : Fin 6) :
    Fuel C (ceiling C L) (input u i) := by
  have m : Measurable (input u i) :=
    (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)
  have n : ∀ᵐ x, 0 ≤ input u i x := (species_ae a.box i).mono fun _ t => t.1
  have j : ∀ᵐ x, ‖input u i x‖ ≤ C :=
    (species_ae a.box i).mono fun _ t => (Real.norm_of_nonneg t.1).le.trans t.2
  let G := (closedBall (0:Space) L).indicator (fun _ => C)
  have k : Integrable G := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have b : ∀ᵐ x, ‖input u i x‖ ≤ G x := by
    filter_upwards [j,species_ae a.support i] with x jx o
    by_cases h : x ∈ closedBall (0:Space) L
    · rwa [show G x = C by exact indicator_of_mem h _]
    unfold G input
    rw [indicator_of_notMem h,o h,norm_zero]
  have t := k.mono' m.aestronglyMeasurable b
  refine ⟨⟨m,n,t⟩,j,(integral_mono_ae t.norm k b).trans_eq ?_⟩
  unfold G
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul]
  rfl

theorem error_congr {f g : Space → ℝ} (a : f =ᵐ[volume] g) (η : ℝ) :
    error η f = error η g := by
  apply integral_congr_ae
  filter_upwards with h
  apply congrArg (cost η h * ·)
  apply integral_congr_ae
  filter_upwards [a,(measurePreserving_sub_right volume h).quasiMeasurePreserving.ae a]
    with x b c
  rw [b,c]

/-- Translation in momentum of a single daughter at a physical, unsmoothed
cell. Only the two incident fuel errors enter on the right. -/
theorem moving (P : Parameters) (a : ProductChart out) (o : Channel out)
    (c : 0 ≤ C) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η : ℝ} {u : Cell}, Kinetic.Packed P C L u →
      0 < η → ∀ s : Space, ‖s‖ ≤ η →
      (∫ x, ‖Reaction.density P out u (x+s) - Reaction.density P out u x‖) ≤
        K * (η + error η (input u 0) + error η (input u 1)) := by
  obtain ⟨K,k,m⟩ := source_shift a o P c (ceiling_nonneg c L)
  refine ⟨K,k,?_⟩
  intro η u j p s hs
  have t := (physical_fuels P j.fuel le_rfl).birth a o
  apply le_trans _ (m (packed_fuel j 0) (packed_fuel j 1) p s hs)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [t,(measurePreserving_add_right volume s).quasiMeasurePreserving.ae t]
    with x h w
  rw [h,w]
  rfl

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
