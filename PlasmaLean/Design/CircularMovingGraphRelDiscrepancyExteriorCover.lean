/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorWeak
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFiber
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # One exceptional set for the entire open exterior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy.Exterior
open Column Column.Sheet Column.Change Wedge.Remove
open Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Average (Spacetime)
open Transport

def Unchanged (A : ℝ) (x : Space) (R L : ℝ) (gap : Spacetime → ℝ)
    (M : Fin 6 → XP → ℝ) : Prop :=
  (∀ᵐ y ∂volume.restrict (window A x R), gap y = 0) ∧
  ∀ i, M i =ᵐ[coneMeasure A x R L] 0

theorem cover {D : Set Spacetime} {gap : Spacetime → ℝ} {M : Fin 6 → XP → ℝ} {L : ℝ}
    (patch : ∀ y ∈ D, ∃ A R, y ∈ window A y.snd R ∧ Unchanged A y.snd R L gap M) :
    ∀ᵐ y : Spacetime, y ∈ D → gap y = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, M i (y,p) = 0 := by
  choose A R g using patch
  let W := fun y : D => window (A y y.property) y.val.snd (R y y.property)
  have h (y : D) : IsOpen (W y) :=
    (isOpen_Ioo.preimage (WithLp.continuous_fst ..)).inter
      (isOpen_ball.preimage (WithLp.continuous_snd ..))
  obtain ⟨s,c,w⟩ := (isLindelof_iff_lindelofSpace.mpr
    (inferInstance : LindelofSpace D)).elim_countable_subcover W h
      (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(g y hy).1⟩)
  have : Countable s := c.to_subtype
  have e (u : s) : ∀ᵐ y : Spacetime, y ∈ W u.val → gap y = 0 ∧
      ∀ i, ∀ᵐ p ∂Average.ν L, M i (y,p) = 0 := by
    obtain ⟨k,m⟩ := (g u.val u.val.property).2
    apply (ae_restrict_iff' (h u.val).measurableSet).mp
    filter_upwards [k,ae_all_iff.mpr (fun i => Measure.ae_ae_of_ae_prod (m i))]
      with y a b
    exact ⟨a,b⟩
  filter_upwards [ae_all_iff.mpr e] with x hx j
  obtain ⟨y,i,l⟩ := mem_iUnion₂.mp (w j)
  exact hx ⟨y,i⟩ l

theorem outside (c : Coordinates) {T Z L : ℝ} {D : Set Space}
    {gap : Spacetime → ℝ} {M : Fin 6 → XP → ℝ}
    (op : IsOpen D)
    (patch : ∀ a ∈ D, ∀ A R : ℝ, 0 < A → A < T → 0 < R → ball a R ⊆ D →
      R+A < |c.axial a| → R+A < Z-|c.axial a| → Unchanged A a R L gap M) :
    ∀ᵐ y : Spacetime, y.fst ∈ Ioo 0 T ∧ y.snd ∈ D ∧
      y.fst < |c.axial y.snd| ∧ |c.axial y.snd| < Z-y.fst →
      gap y = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, M i (y,p) = 0 := by
  apply cover (D:={y | y.fst ∈ Ioo 0 T ∧ y.snd ∈ D ∧
      y.fst < |c.axial y.snd| ∧ |c.axial y.snd| < Z-y.fst})
  rintro y ⟨⟨pt,lt⟩,m,h,k⟩
  obtain ⟨r,p,b⟩ := isOpen_iff.mp op y.snd m
  obtain ⟨A,g,e⟩ := exists_between (lt_min lt (lt_min h (show y.fst < Z-|c.axial y.snd| by linarith)))
  obtain ⟨a,u,v⟩ := lt_min_iff.mp e |>.imp_right lt_min_iff.mp
  obtain ⟨R,j,z⟩ := exists_between (lt_min p (lt_min (sub_pos.mpr u) (sub_pos.mpr v)))
  obtain ⟨q,d,f⟩ := lt_min_iff.mp z |>.imp_right lt_min_iff.mp
  exact ⟨A,R,⟨⟨pt,g⟩,mem_ball_self j⟩,patch _ m A R (pt.trans g) a j
    ((ball_subset_ball q.le).trans b) (by linarith) (by linarith)⟩
end Discrepancy.Exterior
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
