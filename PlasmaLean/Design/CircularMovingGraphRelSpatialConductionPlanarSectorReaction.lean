/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMoment

/-! # The nonlinear reaction cost for two arbitrary phase densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {g k : Densities} {f : Space → ℝ}

theorem comparison_output (par : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ K ≥ (0:ℝ), ∀ {g k : Densities} {z : ℝ × ℝ}, PhaseBox C g → PhaseBox C k →
      Packed par C L (cellsOf L g z) → Packed par C L (cellsOf L k z) → ∀ i : Fin 6,
      (∫ p, |Comparison.output d par (cellsOf L g z) i p -
        Comparison.output d par (cellsOf L k z) i p|) ≤ K * overall g k L z := by
  obtain ⟨K,p,h⟩ := Sheet.comparison par d C L pc
  refine ⟨K,p,?_⟩
  intro g k z a b u v i
  let Q := Comparison.output d par (cellsOf L g z)
  let Z := Comparison.output d par (cellsOf L k z)
  have t := h (LinearIsometryEquiv.refl ℝ Space)
    (ε:=1) (V:=fun _ _ => 1) (F:=fun j => Change.density L g j z)
    (G:=fun j => Change.density L k j z) (Q:=Q) (Z:=Z)
    (fun _ => Or.inr rfl) zero_lt_one le_rfl u v (fun j => (Change.density_slot a j L z).symm)
    (fun j => (Change.density_slot b j L z).symm) (fun _ => EventuallyEq.rfl)
    (fun _ => EventuallyEq.rfl)
  have id (x : Space) : LinearIsometryEquiv.refl ℝ Space x = x := rfl
  simp only [Comparison.gap,Comparison.distW,Function.comp_apply,id,
    one_mul,← distance_slot] at t
  exact (Finset.single_le_sum (f:=fun j => ∫ p, |Q j p-Z j p|)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)).trans t

theorem reaction_difference (par : Parameters) (d : Calibrated) (C L : ℝ)
    (pc : 0 ≤ C) (i : Fin 6) :
    ∃ K ≥ (0:ℝ), ∀ {g k : Densities} {z : ℝ × ℝ}, PhaseBox C g → PhaseBox C k →
      Packed par C L (cellsOf L g z) → Packed par C L (cellsOf L k z) →
      |normalReaction d par L g i z - normalReaction d par L k i z| ≤ K * overall g k L z := by
  obtain ⟨K,p,h⟩ := comparison_output par d C L pc
  have c := (normalSpeed_smooth L i).continuous
  obtain ⟨A,b⟩ := (normalSpeed_compact L i).exists_bound_of_continuous c
  have pa := (norm_nonneg _).trans (b 0)
  refine ⟨K*A,mul_nonneg p pa,?_⟩
  intro g k z a u l r
  have j := Comparison.output_int l d i
  have m := Comparison.output_int r d i
  have v := ae_of_all volume b
  erw [normalReaction,normalReaction,normalInput,source_place,source_place,
    ← integral_sub (j.mul_bdd c.aestronglyMeasurable v)
      (m.mul_bdd c.aestronglyMeasurable v),← Real.norm_eq_abs]
  apply le_trans _ ((mul_le_mul_of_nonneg_right (h a u l r i) pa).trans_eq (by ring))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((j.sub m).abs.mul_const A) (.of_forall fun p => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (b p) (abs_nonneg _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
