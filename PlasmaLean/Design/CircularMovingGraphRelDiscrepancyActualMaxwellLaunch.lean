/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSheet
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchShield

/-! # Neutrality and compact velocity support of physical launch cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

open Column GraphMetric GraphMetric.PlanarCap

theorem seed_cap {q : Fin 6 → ℝ} (a : Seed q) :
    ∃ K, Kinetic.Supported K (seedCell a) := by
  obtain ⟨K,h⟩ := a.compact.exists_bound_of_continuousOn
    (f := fun p => p.2) continuous_snd.continuousOn
  refine ⟨K,?_⟩
  filter_upwards [seedCell_ae a] with p hp z
  exact hp.trans (image_eq_zero_of_notMem_tsupport fun m =>
    z (mem_closedBall_zero_iff.mpr (h _ m)))

theorem finite_launch {a : Preparation} {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9)
    (e : ℝ) (I O : Set Space) :
    ∃ (init : Space → Cell) (K : ℝ),
      (∀ᵐ u, ∀ᵐ p ∂Species.μ, particles x y 1 I O (u,p) = init u p) ∧
      (∀ᵐ u, integralTest (Kinetic.chargeTest e) (init u) = 0) ∧
      (∀ᵐ u, Kinetic.Supported K (init u)) := by
  classical
  let l := initialSeed x e 1 zero_le_one
  let r := initialSeed y e (1*0.9) (by norm_num)
  let v := vacuumSeed (charges e)
  let pick := fun z => if z ∈ I then l else if z ∈ O then r else v
  obtain ⟨L,hl⟩ := seed_cap l
  obtain ⟨R,hr⟩ := seed_cap r
  obtain ⟨W,hw⟩ := seed_cap v
  let K := max L (max R W)
  refine ⟨fun u => seedCell (pick u),K,?_,ae_of_all _ fun _ => seedCell_neutral _,?_⟩
  · filter_upwards with u
    filter_upwards [seedCell_ae (pick u)] with p hp
    rw [hp,particles]
    unfold pick
    split_ifs <;> rfl
  · have aux {A : ℝ} {z : Cell} (u : Kinetic.Supported A z) (h : A ≤ K) :
        Kinetic.Supported K z :=
      u.mono fun _ hu j => hu (fun b => j (closedBall_subset_closedBall h b))
    filter_upwards with u
    unfold pick
    split_ifs
    · exact aux hl (le_max_left _ _)
    · exact aux hr ((le_max_left _ _).trans (le_max_right _ _))
    · exact aux hw ((le_max_right _ _).trans (le_max_right _ _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
