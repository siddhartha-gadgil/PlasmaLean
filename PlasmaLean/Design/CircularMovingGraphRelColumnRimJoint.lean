/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimTerminal

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem joint {T : ℝ} {J : Y × Y → ℝ} (p : 0 ≤ T) (j : Integrable J) :
    JointInt T (fun _ => J) ∧ total T (fun _ => J) = T * ∫ x, J x := by
  have b : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 T)) := integrable_const _
  refine ⟨?_,?_⟩
  · unfold JointInt
    have i := b.mul_prod j
    simp only [one_mul] at i
    exact i
  rw [total,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left p,smul_eq_mul]

theorem spacetime (i : Fin 6) (α : ℝ) {P₀ : ℝ} (p : 1 ≤ P₀) (wide : L+1 ≤ P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε η : ℝ, ∀ v : ℝ → ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ ε^2/2 →
    Variation.Weight ε v → ∀ z : ℝ, 1/η ≤ z → ∃ J : ℝ → Y × Y → ℝ,
      JointInt T J ∧ (∀ t x, 0 ≤ J t x) ∧ total T J ≤ C*(1+log (1/ε)) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Y × Y,
        |fderiv ℝ (ringCut z P₀ (2*η)) x.1 (speciesFlow r i t x.1)| *
        Variation.base v x.1 * rectangle η η (x.2-x.1) *
        phi (Multiplier.depth α η x.1) (increment η (speciesPhase r i t) x) ≤ J t x ∧
        ringCut z P₀ (2*η) x.1 * Variation.base v x.1 * rectangle η η (x.2-x.1) ≤ J t x := by
  obtain ⟨C,c,j⟩ := estimates r i α p wide
  refine ⟨T*C,mul_nonneg r.pt.le c,fun ε η v a b h s d z k => ?_⟩
  obtain ⟨J,m,n,g,u⟩ := j ε η v a b h s d z k
  obtain ⟨l,o⟩ := joint r.pt.le m
  exact ⟨fun _ => J,l,fun _ => n,o.le.trans ((mul_le_mul_of_nonneg_left g r.pt.le).trans_eq
    (mul_assoc _ _ _).symm),u⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
