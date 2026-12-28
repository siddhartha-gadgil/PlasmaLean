/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceRestored

/-! # Joint continuous traces for signed SI readings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup
variable {τ β c ε P₀ R₀ N Q D C Λ tol ρ γ η U M T J : ℝ}
    {w : Device τ β} {X : Zone w.a c 1} {Y : Zone w.a c 0.9}
    {par : Parameters} {sens : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol}
    {α : Fin 6 → ℝ} {i : Fin 6}
    {p g : Space}
open Spatial


variable {Y₁ : Type} [TopologicalSpace Y₁] {S : Set Y₁}

theorem Approximable.mul {F : ℝ → Y₁ → ℝ} (m : Approximable S F) (c : ℝ) :
    Approximable S (fun b y => c * F b y) := by
  intro e pe
  obtain ⟨g,h,k⟩ := m (e/(|c|+1)) (by positivity)
  refine ⟨fun y => c*g y,continuousOn_const.mul h,?_⟩
  filter_upwards [k] with b hb y hy
  rw [←mul_sub,abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _))
    ((le_div_iff₀' (by positivity)).mp (hb y hy))

theorem Approximable.sum {F : Fin 6 → ℝ → Y₁ → ℝ} (m : ∀ i, Approximable S (F i)) :
    Approximable S (fun b y => ∑ i, F i b y) := by
  intro e pe
  choose g c h using fun i => m i (e/6) (by positivity)
  refine ⟨fun y => ∑ i, g i y,continuousOn_finsetSum _ (fun i _ => c i),?_⟩
  filter_upwards [eventually_all.mpr h] with b hb y hy
  rw [←Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact (Finset.sum_le_sum (fun i _ => hb i y hy)).trans_eq (by simp; ring)

theorem Approximable.congr {F G : ℝ → Y₁ → ℝ} (m : Approximable S F)
    (e : ∀ b > 0, ∀ y ∈ S, G b y = F b y) : Approximable S G := by
  intro a pa
  obtain ⟨g,c,h⟩ := m a pa
  refine ⟨g,c,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with b pb hb y hy
  rw [e b pb y hy]
  exact hb y hy

variable (v : FlowData run.cells α)

include v in
theorem restored (he : 0 < ε) (pl : 0 < Λ) (pb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 10) (z : ℝ) :
    blur (amperes run t) (SI.light*b) (SI.light*z) =
      ∑ i, (currentFactor ε * charges (chargeUnit ε) i) * reading run.cells i b (t,z) := by
  rw [blur_si he pl pb ht,←integral_const_mul]
  have h (i : Fin 6) := (sample_int (column_int v i t) pb z).const_mul
    (currentFactor ε * charges (chargeUnit ε) i)
  simp_rw [reading,sample,←integral_const_mul]
  rw [←integral_finsetSum _ (fun i _ => h i)]
  apply integral_congr_ae
  filter_upwards with x
  rw [flow_scale he]
  simp only [Finset.mul_sum,currentFactor]
  refine Finset.sum_congr rfl ?_
  intro i _
  have l := light_pos
  field_simp

include v in
/-- A signed SI reading through the positive radial half-plane. Widths
and centers in this formula use the model length, in light-seconds. -/
theorem physical (he : 0 < ε) (pl : 0 < Λ) (pα : ∀ i, 0 < α i) (pδ : 0 < ρ) :
    Approximable (window ρ) (fun b y =>
      blur (amperes run y.1) (SI.light*b) (SI.light*y.2)) := by
  have k := Approximable.sum fun i =>
    (kinetic_trace v pδ (pα i)).mul (currentFactor ε * charges (chargeUnit ε) i)
  exact k.congr (fun b pb y hy => restored v he pl pb (Icc_subset_Icc_left pδ.le hy.1) _)


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
