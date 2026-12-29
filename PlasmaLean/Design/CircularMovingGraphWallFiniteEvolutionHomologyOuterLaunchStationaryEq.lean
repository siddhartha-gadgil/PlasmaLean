/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryTest

/-! # Physical work depends solely on the material normal component -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


variable {Φ : Space ≃ₜ Space} {B : Space → Space}

theorem field_unique (b : Side D B) (m : Gap.Static D B Φ Y) (k : Gap.Static D B Φ X) :
    Y =ᵐ[volume.restrict (Φ '' D)] X := by
  have e : Same (Φ '' D) Y X := fun F f => (k.flux.2 F f).trans (m.flux.2 F f).symm
  have l := null_difference (moved_compact _ b.cp) m.flux.1 k.flux.1 e
  have j : (∫ y in Φ '' D, ‖(X-Y) y‖^2) = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq,Pi.sub_apply,inner_sub_left]
    change (∫ y in Φ '' D, ⟪X y,(X-Y) y⟫ - ⟪Y y,(X-Y) y⟫) = 0
    rw [integral_sub (pair_int k.flux.1 l.mem) (pair_int m.flux.1 l.mem),
      k.orth _ l,m.orth _ l,sub_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) (square_int l.mem)).mp j] with x hx
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm


def chartWork (D : Set Space) (Φ : Space ≃ₜ Space) (Y Z : Space → Space) :=
  ∫ y in Φ '' D, first (Z ∘ Φ.symm) Y 0 y

theorem work_unique (b : Side D B) (m : Gap.Static D B Φ Y) (k : Gap.Static D B Φ X)
    (Z : Space → Space) : chartWork D Φ Y Z = chartWork D Φ X Z := by
  apply integral_congr_ae
  filter_upwards [field_unique b m k] with y h
  simp [first,total,h]

theorem work_sub (b : Side D B) (g : Chart W V Φ) (m : Gap.Static D B Φ Y)
    (z : ContDiff ℝ 2 Z) (x : ContDiff ℝ 2 X) :
    chartWork D Φ Y (Z-X) = chartWork D Φ Y Z - chartWork D Φ Y X := by
  have i (T : Space → Space) (c : ContDiff ℝ 2 T) :
      IntegrableOn (first (T ∘ Φ.symm) Y 0) (Φ '' D) :=
    first_integrable (moved_compact _ b.cp) (Φ.measurableEmbedding.measurableSet_image' b.md)
      m.flux.1 (continuousOn_const (c:=0)) (fun _ _ =>
        ((c.comp g.backward).of_le (by norm_num)).contDiffAt)
  unfold chartWork
  rw [← integral_sub (i Z z) (i X x)]
  apply integral_congr_ae
  filter_upwards with y
  have h : fderiv ℝ ((Z-X) ∘ Φ.symm) y =
      fderiv ℝ (Z ∘ Φ.symm) y - fderiv ℝ (X ∘ Φ.symm) y :=
    fderiv_sub ((z.comp g.backward).differentiable (by norm_num) y)
      ((x.comp g.backward).differentiable (by norm_num) y)
  simp [first,fieldDiv,divOp,h,inner_sub_left,Finset.sum_sub_distrib]
  ring

include u

theorem work_normal (g : Chart W V Φ) (b : ContDiff ℝ 3 Φ)
    (m : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y)
    (z : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ)
    (x : ContDiff ℝ 2 X) (d : EqOn X 0 Wᶜ)
    (e : trace Ψ o (pulledTest Φ Z) = trace Ψ o (pulledTest Φ X)) :
    chartWork (W \ core v.S v.w) Φ Y Z = chartWork (W \ core v.S v.w) Φ Y X := by
  apply sub_eq_zero.mp
  rw [← work_sub (outer_side u) g m z x]
  apply stationary u g b m (z.sub x)
  · intro y hy
    simp [r hy,d hy]
  funext y
  simp only [trace,pulledTest,map_sub,inner_sub_left,Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun e y)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
