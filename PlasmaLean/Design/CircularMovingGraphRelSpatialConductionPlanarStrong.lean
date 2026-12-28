/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSeam

/-! # Strong convergence to free streaming on the expanding fan -/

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

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

variable {η J : ℝ}

theorem budget_nonneg {y : RayPoint} (ph : 0 < h) (pe : 0 < ε)
    (hz : 8*h ≤ Z) (py : 0 ≤ y.1.1)
    (lab : ∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε) :
    0 ≤ budget r i f h ε y :=
  (mul_nonneg (positive ph py (speed i y.2)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
    (dominated r ph pe hz py lab)

theorem pointwise (b : PhaseBox J (ballistic l r₀))
    (ph : 0 < h) (pe : 0 < ε) (pη : 0 < η) (hz : 8*h ≤ Z)
    (lab : ∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε)
    {y : RayPoint} (hy : y ∈ fanRegion h L) :
    |linePhase r.b r.g i y.1 y.2 - ballistic l r₀ i y.1 y.2| ≤
      (seam i η h).indicator (fun _ => r.C + J) y + budget r i f h ε y / (floor*η) := by
  have u := mul_pos floor_pos pη
  by_cases v : y ∈ seam i η h
  · rw [indicator_of_mem v]
    apply le_add_of_le_of_nonneg _ (div_nonneg (budget_nonneg r ph pe hz hy.1.1.1.le lab) u.le)
    obtain ⟨a₁,a₂⟩ := (r.solution.bounds.phase i).2 y.1 y.2
    obtain ⟨b₁,b₂⟩ := (b i).2 y.1 y.2
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg a₁,abs_of_nonneg b₁]
    exact add_le_add a₂ b₂
  have eq : phaseOf (speciesPhase r i) y = linePhase r.b r.g i y.1 y.2 :=
    indicator_of_mem hy.2 _
  rw [indicator_of_notMem v,zero_add,off_seam l r₀ ph pη hz hy v,← eq,le_div_iff₀ u,mul_comm]
  have c := dominated r (y:=y) ph pe hz hy.1.1.1.le lab
  rw [← mul_assoc] at c
  apply le_trans _ c
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have m : η*h < |offset (Front.velocity i y.2) y.1| := not_le.mp v
  have d := coercive ph hy.1.1 hy.1.2.1 hy.1.2.2 (speed i y.2)
  apply le_trans _ (mul_le_mul d m.le (mul_pos pη ph).le
    ((div_pos floor_pos ph).le.trans d))
  exact le_of_eq (by field_simp)

theorem strong_price (b : PhaseBox J (ballistic l r₀))
    (ph : 0 < h) (pe : 0 < ε) (pη : 0 < η) (hz : 8*h ≤ Z) (ht : 4*h ≤ T)
    (cap : L < R)
    (lab : ∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε)
    (j : Integrable (budget r i f h ε) (Front.region T R)) :
    phaseError (linePhase r.b r.g) (ballistic l r₀) i h L ≤
      2 * volume.real (ball (0:Space) R) * η * h^2 * (r.C + J) +
        (∫ y, budget r i f h ε y ∂Front.region T R) / (floor*η) := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  have m := fan_le (by linarith : h ≤ T) cap
  have u : 0 ≤ᵐ[Front.region T R] budget r i f h ε := by
    unfold Front.region
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T)] with y hy
    exact budget_nonneg r ph pe hz hy.1.le lab
  have k := (integrableOn_const (C:=r.C+J) (region_finite h L).ne).integrable.indicator
    (seam_meas i η h)
  have v := (j.mono_measure m).div_const (floor*η)
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (k.add v) ?_).trans
  · rw [integral_add' k v,integral_indicator_const _ (seam_meas i η h),smul_eq_mul,
      integral_div]
    have pos : 0 ≤ r.C + J := by
      obtain ⟨a₁,a₂⟩ := (r.solution.bounds.phase i).2 0 0
      obtain ⟨b₁,b₂⟩ := (b i).2 0 0
      exact add_nonneg (a₁.trans a₂) (b₁.trans b₂)
    exact add_le_add (mul_le_mul_of_nonneg_right (seam_limit i pη ph cap) pos)
      (div_le_div_of_nonneg_right (integral_mono_measure m u j) (mul_pos floor_pos pη).le)
  filter_upwards [ae_restrict_mem (region_meas h L)] with y hy
  exact pointwise r b ph pe pη hz lab hy

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
