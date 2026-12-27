/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLine
public import PlasmaLean.Design.CircularMovingGraphRelCapVacuum
public import PlasmaLean.Design.CircularMovingGraphRelColumnBand

/-! # Passing spatial vacuum to the actual phase limit on a stopped sample -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {S L C b Z R : ℝ} {s : Transfer.Sensors} {P : Parameters}
  {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
  {g : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}

/-- Every particle-free region common to the histories up to their individual
stop times is still particle-free in the limiting phase. -/
theorem sample_vacuum_ae (w : Pulse.Sample T f S L C 0 s P F z g)
    {D : ℝ → Set Space}
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, y.1 ∉ D t → f n t y = 0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      x ∉ D t → cellsOf L g (WithLp.toLp 2 (t,x)) = 0 := by
  have mk : MeasurableSet (Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have e := ae_all_iff.mpr (aligned_cell w.represents w.cap 0 z)
  have p : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [patch_ae mk w.regional.cells S,ae_restrict_of_ae e,
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae p] with t l eq h i
  have j : t ∈ Ioo 0 S := ⟨h.1,lt_of_le_of_ne h.2 i⟩
  have k n (d : t ∈ Ioo 0 (T (z n))) :
      ∀ᵐ y : Space, y ∉ D t → atPoint (f (z n) t) y = 0 :=
    Pulse.Sample.fiber_zero (v _ t (Ioo_subset_Icc_self d))
  filter_upwards [l,ae_all_iff.mpr eq,ae_all_iff.mpr fun n => ae_all_iff.mpr (k n)]
    with y h₀ e₀ q off
  apply Pulse.Sample.cell_zero (h₀ j)
  filter_upwards [eventually_inside w.reach w.mono j] with n d
  rw [e₀ n d,Pi.zero_apply,add_zero]
  exact q n d off

/-- Joint null-set form for testing products on spacetime. -/
theorem sample_vacuum (w : Pulse.Sample T f S L C 0 s P F z g)
    {D : ℝ → Set Space}
    (md : MeasurableSet {u : ℝ × Space | u.2 ∈ D u.1})
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, y.1 ∉ D t → f n t y = 0) :
    ∀ᵐ u ∂strip S, u.2 ∉ D u.1 → cellsOf L g (WithLp.toLp 2 u) = 0 := by
  let H := w.regional.limit.mk (cellsOf L g)
  have c : Measurable (fun u : ℝ × Space => ‖H (WithLp.toLp 2 u)‖) :=
    w.regional.limit.stronglyMeasurable_mk.norm.measurable.comp (WithLp.measurable_toLp _ _)
  have j : ∀ᵐ u ∂strip S, cellsOf L g (WithLp.toLp 2 u) = H (WithLp.toLp 2 u) :=
    slab_cartesian w.regional.limit.ae_eq_mk
  have k : ∀ᵐ u ∂strip S, u.2 ∉ D u.1 → ‖H (WithLp.toLp 2 u)‖ = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (md.compl.imp (measurableSet_eq_fun c measurable_const))).mpr
    filter_upwards [sample_vacuum_ae w v,Measure.ae_ae_of_ae_prod j] with t h e
    filter_upwards [h,e] with x d l a
    rw [← l,d a,norm_zero]
  filter_upwards [j,k] with u a d l
  exact a.trans (norm_eq_zero.mp (d l))

theorem sample_normal (w : Pulse.Sample T f S L C 0 s P F z g)
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, Z+1+t < |⟪y.1,axis⟫| → f n t y = 0) :
    ∀ᵐ u ∂strip S, Z+1+u.1 < |u.2 2| → cellsOf L g (WithLp.toLp 2 u) = 0 := by
  have c : Continuous (fun u : ℝ × Space => |⟪u.2,axis⟫|) :=
    (continuous_snd.inner continuous_const).abs
  have m : MeasurableSet {u : ℝ × Space | |⟪u.2,axis⟫| ≤ Z+1+u.1} :=
    measurableSet_le c.measurable (measurable_const.add measurable_fst)
  have h := sample_vacuum (D:=fun t => {x | |⟪x,axis⟫| ≤ Z+1+t}) w m
    (fun n t a => (v n t a).mono fun _ l d => l (not_le.mp d))
  filter_upwards [h] with u j l
  apply j
  rw [show ⟪u.2,axis⟫ = u.2 2 by simp [axis,coord,PiLp.inner_apply]]
  exact l.not_ge

theorem sample_off (w : Pulse.Sample T f S L C 0 s P F z g)
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, Z+1+t < |⟪y.1,axis⟫| → f n t y = 0)
    (wide : Z+1+S ≤ b-2) :
    ∀ᵐ u ∂strip S, ‖lateral u.2‖ ≤ 1 → b-2 < |u.2 2| →
      cellsOf L g (WithLp.toLp 2 u) = 0 := by
  have j : ∀ᵐ u ∂strip S, u.1 ∈ Ioc 0 S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [sample_normal w v,j] with u h d _ a
  exact h (lt_of_le_of_lt ((add_le_add_right d.2 _).trans wide) a)

/-- The sharp expanding occupied ball, before taking the last-time envelope. -/
theorem sample_ball (w : Pulse.Sample T f S L C 0 s P F z g)
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν,
      y.1 ∉ closedBall 0 (R+t) → f n t y = 0) :
    ∀ᵐ u ∂strip S, u.2 ∉ closedBall 0 (R+u.1) → cellsOf L g (WithLp.toLp 2 u) = 0 := by
  apply sample_vacuum (D:=fun t => closedBall 0 (R+t)) w _ v
  simp only [mem_closedBall_zero_iff]
  exact measurableSet_le measurable_snd.norm (measurable_const.add measurable_fst)

theorem sample_symmetry (w : Pulse.Sample T f S L C 0 s P F z g)
    (p : ∀ n, ∀ t ∈ Icc 0 (T n), Parallel (f n t) b) :
    Symmetric S b L g := by
  apply Symmetric.of_representatives (T:=T ∘ z) (f:=f ∘ z) w.bound w.allTimes
  · intro i n
    have e : Pulse.move 0 = id := by
      funext x
      rw [Pulse.move,show Pulse.offset 0 = 0 from rfl,add_zero]
      rfl
    have a : centered F 0 z i n = F i (z n) := by
      funext x
      rw [centered,Pi.zero_apply,e,id_eq]
    rw [a]
    exact w.represents i (z n)
  intro t ht
  filter_upwards [eventually_inside w.reach w.mono ht] with n d
  exact ⟨d.2.le,p (z n) t (Ioo_subset_Icc_self d)⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
