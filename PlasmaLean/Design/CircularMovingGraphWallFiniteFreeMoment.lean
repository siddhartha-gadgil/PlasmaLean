/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeVanishing

/-! # Equality of the closed-test moments in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- Equality of the two Jacobian-weighted periods of a smooth test. -/
private theorem smooth_moment (w : Chart W V Φ) (t : Chart W X χ)
    (s : Side D B) (globalB : GlobalMagnetic Z) (eq : EqOn Z B D)
    (e : Φ '' D = χ '' D) (h : PlasmaTest (Φ '' D) Y) (c : ContDiff ℝ 1 Y)
    (a : BoundaryNull D (discrepancy Φ χ Y)) :
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) = ∫ x in χ '' D, ⟪pushField χ B x,Y x⟫ := by
  have d := pull_smooth w.smooth c
  have k := pull_smooth t.smooth c
  have z := a.annihilate (d.sub k) s.md s.cp (discrepancy_curl w.smooth t.smooth c e h)
    globalB eq
  have int (P : Space → Space) (p : ContDiff ℝ 1 P) :
      IntegrableOn (fun x => ⟪B x,P x⟫) D := by
    have l : MemLp P 2 (volume.restrict D) :=
      (shell_mem s.cp p.continuous.continuousOn).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    have m := globalB.1.restrict D
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp Z) (l.toLp P)).congr
    filter_upwards [m.coeFn_toLp,l.coeFn_toLp,ae_restrict_mem s.md] with x r y j
    rw [r,y,eq j]
  simp only [discrepancy,Pi.sub_apply,inner_sub_right] at z
  rw [integral_sub (int _ d) (int _ k),sub_eq_zero] at z
  rw [push_pair s.md (w.smooth.of_le (by norm_num)) (w.backward.of_le (by norm_num)),
    push_pair s.md (t.smooth.of_le (by norm_num)) (t.backward.of_le (by norm_num))]
  exact z

/-- No homotopy of the two lifts within the cell is required. -/
theorem equal_moments (w : Chart W V Φ) (t : Chart W X χ)
    (s : Side D B) (globalB : GlobalMagnetic Z) (eq : EqOn Z B D)
    (e : Φ '' D = χ '' D)
    (a : ∀ Y, ContDiff ℝ 1 Y → BoundaryNull D (discrepancy Φ χ Y))
    (test : PlasmaTest (Φ '' D) Y) :
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) = ∫ x in χ '' D, ⟪pushField χ B x,Y x⟫ := by
  obtain ⟨Ω,op,l,c⟩ := test.1
  obtain ⟨L,d,_,p⟩ := cut_regular (moved_compact Φ s.cp) op l (by norm_num) c
  have h : PlasmaTest (Φ '' D) L := by
    refine ⟨⟨univ,isOpen_univ,subset_univ _,d.contDiffOn⟩,?_⟩
    intro x hx
    rw [fieldCurl,(p x (subset_closure hx)).fderiv_eq]
    exact test.2 x hx
  have same := smooth_moment w t s globalB eq e h d (a L d)
  have r : EqOn L Y (Φ '' D) := fun x hx => (p x (subset_closure hx)).self_of_nhds
  have u : MeasurableSet (χ '' D) := by
    rw [χ.image_eq_preimage_symm]
    exact s.md.preimage χ.symm.continuous.measurable
  rw [e] at same r ⊢
  refine Eq.trans (setIntegral_congr_fun u (fun x hx => ?_)) (same.trans ?_)
  · rw [r hx]
  exact setIntegral_congr_fun u fun x hx => by rw [r hx]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
