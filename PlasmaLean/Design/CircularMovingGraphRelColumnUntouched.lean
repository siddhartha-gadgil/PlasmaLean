/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAgreement
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeSide

/-! # Exact radial cells on the untouched parts of the normal line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : ℝ → Cell} {χ : Pulse.Exterior.Profile} {ψ : ℝ × Space → ℝ}

theorem prefixes {p : ℝ × ℝ → Prop}
    (h : ∀ y ∈ Ioo 0 T, ∀ᵐ z ∂Planar.slab y, p z) :
    ∀ᵐ z ∂Planar.slab T, p z := by
  have k (s : ℝ) : Planar.slab s =
      (volume.prod (volume : Measure ℝ)).restrict (Ioo 0 s ×ˢ univ) := by
    rw [Planar.slab,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_prod_eq_prod_univ]
  have m (s : ℝ) : MeasurableSet (Ioo 0 s ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have a (s : ℚ) : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, ((s:ℝ) ∈ Ioo 0 T →
      z ∈ (Ioo 0 (s:ℝ) ×ˢ univ) → p z) := by
    by_cases b : (s:ℝ) ∈ Ioo 0 T
    · have l := h s b
      rw [k,ae_restrict_iff' (m _)] at l
      exact l.mono fun _ i _ => i
    exact ae_of_all _ fun _ i => (b i).elim
  rw [k,ae_restrict_iff' (m _)]
  filter_upwards [ae_all_iff.mpr a] with z h hz
  obtain ⟨s,l,r⟩ := exists_rat_btwn hz.1.2
  exact h s ⟨hz.1.1.trans l,r⟩ ⟨⟨hz.1.1,l⟩,trivial⟩

/-- A shrinking spatial cone is sufficient to identify the normal phase
and both driven fields simultaneously. The spatial cuts at ±Z are
arbitrary. The comparison works up to the first wave from either cut. -/
theorem Realization.untouched (v : r.Reference V χ) {a : ℝ} (ha : |a| = Z/2)
    (start : V 0 = seedCell (if a < 0 then l else r₀)) :
    ∀ᵐ z ∂Planar.slab T, |z.2-a| + z.1 < Z/2 →
      cellsOf L (linePhase r.b r.g) z = V z.1 ∧ r.Y z = 0 := by
  obtain ⟨α,pa,k⟩ := r.agreement v
  apply prefixes
  intro A hA
  obtain ⟨ψ,c,_,nn,s,pos,q,w⟩ := cone_weight (a • axis) (Z/2) A pa
  have o (t x) (hx : x ∉ ball (0:Space) r.b) : ψ (t,x) = 0 :=
    s t x (fun j => hx (r.cone_ball ha j))
  have free (t) (ht : t ∈ Ioc 0 A) (x : Space) (b : ψ (t,x) ≠ 0) :
      Line.electric H 0 (t,x 2) = 0 :=
    (r.cone_free ha ht.1.le ((pos _ (Ioc_subset_Icc_self ht) x).mp
      ((nn _).lt_of_ne b.symm))).1
  have init : ∀ᵐ x, ψ (0,x) ≠ 0 → atPoint r.x₀ x = V 0 := by
    filter_upwards [r.cone_launch ha] with x j hx
    exact (j (by_contra fun u => hx (s _ _ u))).trans start.symm
  have t : ∀ᵐ z ∂strip A, z.1 ∈ Ioc 0 A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  apply cone_project
  filter_upwards [k hA w c q o free init,t] with z hz ht y
  exact hz ((pos z.1 (Ioc_subset_Icc_self ht) z.2).mpr y)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
