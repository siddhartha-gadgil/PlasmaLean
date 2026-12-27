/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPure
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembert

/-! # Projection onto the axial current of the coupled solution -/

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

open MaxwellGroup.Kernel

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W h b : ℝ}
    {F : ℝ → Total → Total} {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {D : Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Model m q pm k p D axis W ρ M N P R F x₀ u₀ u f)

def Model.drive (_ : Model m q pm k p D axis W ρ M N P R F x₀ u₀ u f) (s : ℝ) :=
  -k.source (project k axis W (current m q pm (f s)))

theorem Model.drive_cont : Continuous r.drive :=
  (k.source_cont.comp ((project_cont k axis W).comp
    ((current m q pm).continuous.comp r.equation.cont))).neg

theorem Model.driven (s : MaxwellGroup.Window T) : u s = forced u₀ r.drive s.val := by
  rw [r.field.equation]
  rw [duhamel _ (extend_cont _ _),duhamel _ r.drive_cont]
  congr 1
  apply intervalIntegral.integral_congr
  intro w hw
  dsimp only
  have h' := uIcc_subset_Icc ⟨le_rfl,p⟩ s.property hw
  change MaxwellGroup.free _
    (-k.source (project k axis W (current m q pm (f (projIcc 0 T p w).val)))) = _
  rw [show (projIcc 0 T p w).val = w from congrArg Subtype.val (projIcc_of_mem p h')]
  rfl

def Model.signal (z : ℝ × ℝ) :=
  -readE (k.observe (r.drive z.1) (z.2 • axis))

theorem Model.signal_cont : Continuous r.signal :=
  (readE.continuous.comp (k.observe_joint.comp ((continuous_snd.smul continuous_const).prodMk
    (r.drive_cont.comp continuous_fst)))).neg

theorem Model.signal_eq (z : ℝ × ℝ) : r.signal z =
    readE (k.observe (k.source (project k axis W (current m q pm (f z.1)))) (z.2 • axis)) := by
  rw [signal,drive,observe_neg,map_neg,neg_neg]

theorem Model.no_magnetic (s : ℝ) (x : Space) :
    readB (k.observe (r.drive s) x) = 0 := by
  rw [drive,observe_neg,map_neg,pure_observe (pure_project m q pm (f s)) x,neg_zero]

/-- Finite speed in the extension of the magnetic data to the outer ball. -/
theorem Model.axis_eq (unit : k.UnitAt h) (small : h ≤ 1)
    (wide : b+T+2+2*b ≤ W)
    (a : ∀ y : Space, ⟪y,axis⟫ = 0 → ‖y‖ ≤ 2*b → Invariant y (b+T+1) u₀)
    {s : ℝ} (hs : s ∈ Icc 0 T) {x : Space} (hx : x ∈ closedBall (0:Space) b) :
    k.observe (forced u₀ r.drive s) x =
      k.observe (forced u₀ r.drive s) (foot axis x) := by
  obtain ⟨d,l⟩ := normal_offset axis_norm x
  have e := l.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by norm_num))
  have i := r.observed unit small d (b := b+T) (by linarith) (a _ d e) hs
    (closedBall_subset_closedBall (by linarith [hs.2] : b ≤ b+T-s) hx)
  rw [projIcc_of_mem p hs,add_sub_cancel] at i
  change k.observe (u ⟨s,hs⟩) _ = k.observe (u ⟨s,hs⟩) _ at i
  rw [r.driven] at i
  exact i.symm

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
