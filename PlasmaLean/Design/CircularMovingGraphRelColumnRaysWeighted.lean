/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRays

/-! # A weighted L¹ bound on the driven normal and transverse modes -/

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


variable {T σ : ℝ} {J : ℝ × ℝ → ℝ} {ψ : ℝ × Space → ℝ}

theorem RayWeight.along (w : RayWeight T ψ) (j : Line.Bounded J) (u : |σ| ≤ 1)
    (x : Space)
    (i : Integrable (fun t => weightedRay ψ J (shiftLine σ (t,x))) (volume.restrict (Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    weightedRay ψ (Line.driven σ J) (shiftLine σ (t,x)) ≤
      ∫ s in Ioc 0 T, weightedRay ψ J (shiftLine σ (s,x)) := by
  let F := fun s => weightedRay ψ J (shiftLine σ (s,x))
  have l : Ioc 0 t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right ht.2
  have m : IntegrableOn F (Ioc 0 T) := i
  have k : IntegrableOn (fun s => J (s,x 2 + σ*s)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp (j.interval σ _ t)
  have non : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] F :=
    ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (w.pos _)
  refine le_trans ?_ (setIntegral_mono_set m non (ae_of_all _ fun _ h => l h))
  rw [weightedRay,projectLine_shift,Line.driven_on _ _ _ ht.1.le,norm_neg,
    intervalIntegral.integral_of_le ht.1.le]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
    (w.pos _)) ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on (k.norm.mul_const _) (m.mono_set l) measurableSet_Ioc ?_
  intro s hs
  rw [weightedRay,projectLine_shift]
  exact mul_le_mul_of_nonneg_left (w.dec σ u x (Ioc_subset_Icc_self (l hs))
    (Ioc_subset_Icc_self ht) hs.2) (norm_nonneg _)

theorem RayWeight.driven (w : RayWeight T ψ) (p : 0 ≤ T)
    (j : Line.Bounded J) (u : |σ| ≤ 1) :
    (∫ x, weightedRay ψ (Line.driven σ J) x ∂strip T) ≤
      T * ∫ x, weightedRay ψ J x ∂strip T := by
  have i := (shift_preserves σ T).integrable_comp_of_integrable (w.response j σ)
  have k := (shift_preserves σ T).integrable_comp_of_integrable (w.source j)
  rw [ray_pair (w.response j σ) σ,ray_pair (w.source j) σ,← integral_const_mul]
  apply integral_mono_ae i.integral_prod_right (k.integral_prod_right.const_mul T)
  filter_upwards [i.prod_left_ae,k.prod_left_ae] with x ix kx
  have b := setIntegral_mono_on ix
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      (fun _ ht => w.along j u x kx ht)
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left p,smul_eq_mul] at b
  exact b

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
