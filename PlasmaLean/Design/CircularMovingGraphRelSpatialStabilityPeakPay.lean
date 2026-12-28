/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensor
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentumTail
public import PlasmaLean.Design.CircularMovingGraphRelMildSource

/-! # A work envelope depending on the endpoint position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


abbrev Curves (v : ℝ≥0) := {γ : ℝ → Space // LipschitzWith v γ}

theorem curves_inhabited (v : ℝ≥0) : Nonempty (Curves v) :=
  ⟨⟨fun _ => 0,LipschitzWith.of_dist_le_mul fun _ _ => by simp; positivity⟩⟩

def cost (D : Flight.Field) (t : ℝ) (γ : ℝ → Space) :=
  ∫ s in (0:ℝ)..t, ‖D.val s (γ s)‖

/-- This is a single integrated bound over paths, with no bound on
the instantaneous field entering the final price. -/
def Budget (v : ℝ≥0) (D : Flight.Field) (T W : ℝ) :=
  ∀ γ, LipschitzWith v γ → cost D T γ ≤ W

theorem Budget.prefix (a : Budget v D T W) (u : LipschitzWith v γ) (h : t ∈ Icc 0 T) :
    cost D t γ ≤ W := by
  have c : Continuous (fun r => ‖D.val r (γ r)‖) :=
    (D.cont.comp (continuous_id.prodMk u.continuous)).norm
  have e := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) 0 t) (c.intervalIntegrable t T)
  have z := intervalIntegral.integral_nonneg (μ:=volume) h.2
    (f:=fun r => ‖D.val r (γ r)‖) (fun _ _ => norm_nonneg _)
  exact ((le_add_of_nonneg_right z).trans_eq e).trans (a _ u)

def recenter (t : ℝ) (x : Space) (γ : ℝ → Space) (s : ℝ) := γ s - γ t + x

theorem centered (t : ℝ) (x : Space) (a : LipschitzWith v γ) :
    LipschitzWith v (recenter t x γ) :=
  LipschitzWith.of_dist_le_mul fun r s => by
    simpa only [recenter,dist_add_right,dist_sub_right] using a.dist_le_mul r s

def work (v : ℝ≥0) (D : Flight.Field) (t : ℝ) (x : Space) :=
  ⨆ γ : Curves v, cost D t (recenter t x γ.val)

theorem Budget.bdd (a : Budget v D T W) (h : t ∈ Icc 0 T) (x : Space) :
    BddAbove (range (fun γ : Curves v => cost D t (recenter t x γ.val))) := by
  refine ⟨W,?_⟩
  rintro _ ⟨γ,rfl⟩
  exact a.prefix (centered _ _ γ.property) h

theorem Budget.controls (a : Budget v D T W) (h : t ∈ Icc 0 T) (x : Space) :
    work v D t x ∈ Icc 0 W := by
  have n := curves_inhabited v
  refine ⟨?_,ciSup_le fun γ => a.prefix (centered _ _ γ.property) h⟩
  obtain ⟨γ⟩ := n
  refine le_trans ?_ (le_ciSup (a.bdd h x) γ)
  exact intervalIntegral.integral_nonneg h.1 (fun _ _ => norm_nonneg _)

theorem Budget.meas (a : Budget v D T W) (h : t ∈ Icc 0 T) : Measurable (work v D t) := by
  refine (lowerSemicontinuous_ciSup (a.bdd h) ?_).measurable
  intro γ
  apply Continuous.lowerSemicontinuous
  have c := γ.property.continuous
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x r => ‖D.val r (recenter t x γ.val r)‖) ?_ continuous_const
  exact (D.cont.comp (continuous_snd.prodMk
    (((c.comp continuous_snd).sub continuous_const).add continuous_fst))).norm

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
