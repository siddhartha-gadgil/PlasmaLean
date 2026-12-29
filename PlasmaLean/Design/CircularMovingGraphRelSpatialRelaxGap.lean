/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSharp

/-! # Comparison of smooth and sharp profiles in laboratory coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


theorem Step.bound (w : Step h e g) (a b s : ℝ) : ‖gate g h a b s‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (w.range_gate _ _ _).1]
  exact (w.range_gate _ _ _).2

theorem Step.difference (w : Step h e g) {D : ℝ} (p : 0 < D)
    (a b s : ℝ) : ‖Conduction.weighted D (sharp a b) s -
      Conduction.weighted D (gate g h a b) s‖ ≤ D⁻¹ := by
  rw [Conduction.weighted,Conduction.weighted,← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p)]
  apply mul_le_of_le_one_right (inv_pos.mpr p).le
  obtain ⟨j,k⟩ := sharp_range a b (D⁻¹*s)
  obtain ⟨l,m⟩ := w.range_gate a b (D⁻¹*s)
  rw [Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def gap (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : Space) :=
  Conduction.weighted (SI.light*Λ) (sharp a b) (z 1) * Conduction.flow r t z -
    Conduction.weighted (SI.light*Λ) f (z 1) * Conduction.flow r t z

theorem gap_eq (w : Step h e g) (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Icc (0:ℝ) 10) (a b : ℝ) :
    currentSI r (cut (sharp a b)) t - currentSI r (cut (gate g h a b)) t =
      ∫ z, gap r a b (gate g h a b) t z := by
  have i := (flow_slice r he pl ht).1
  have p := mul_pos light_pos pl
  rw [Conduction.current_eq r pl,Conduction.current_eq r pl]
  exact (integral_sub
    (product_int i (weighted_sharp ..) (weighted_bound p (sharp_bound a b)))
    (product_int i (weighted_cont _ (w.gate_diff a b).continuous).measurable
      (weighted_bound p (w.bound a b)))).symm

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
