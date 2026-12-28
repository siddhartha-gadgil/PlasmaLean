/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionRecovery
public import PlasmaLean.Design.CircularMovingGraphRelColumnarPassage

/-! # Difference quotients of the displacement flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}


/-- Total magnitude measured by forward difference quotients up to u seconds. -/
def difference (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (u h z : ℝ) :=
  ∫ t in Ioc 0 u, |sharpFlux r t z - sharpFlux r (t+h) z| / h

private theorem shifted {g : ℝ → ℝ} (c : ContinuousOn g (Icc 0 T))
    (p : 0 ≤ h) (d : u+h ≤ T) :
    ContinuousOn (fun t => g (t+h)) (Icc 0 u) :=
  c.comp' (continuous_id.add continuous_const).continuousOn
    (fun _ m => ⟨add_nonneg m.1 p,(add_le_add_left m.2 _).trans d⟩)

theorem TimeControl.difference_cont (q : TimeControl r M) (m : z ∈ Ioo (-SI.light) SI.light)
    (p : 0 < h) (d : u+h ≤ 10) :
    ContinuousOn (fun t => |sharpFlux r t z - sharpFlux r (t+h) z| / h) (Icc 0 u) := by
  have j := (q.lip m).continuousOn
  exact ((j.mono (Icc_subset_Icc_right (by linarith : u ≤ 10))).sub
    (shifted j p.le d)).abs.div_const _

theorem TimeControl.difference_le (q : TimeControl r M) (m : z ∈ Ioo (-SI.light) SI.light)
    (pu : 0 ≤ u) (p : 0 < h) (d : u+h ≤ T) (ten : T ≤ 10) :
    difference r u h z ≤ ∫ t in Ioc 0 T, |sectionCurrent r z t| := by
  let A (t : ℝ) := ∫ x in (0:ℝ)..t, |sectionCurrent r z x|
  have z₀ : (0:ℝ) ≤ 10 := by norm_num
  have ut := d.trans ten
  have f := (q.law m).integrable.norm
  simp only [Real.norm_eq_abs] at f
  have i {b : ℝ} (p₀ : 0 ≤ b) (b₀ : b ≤ 10) :
      IntervalIntegrable (fun t => |sectionCurrent r z t|) volume 0 b :=
    f.mono_set (by rw [uIcc_of_le z₀,uIcc_of_le p₀]; exact Icc_subset_Icc_right b₀)
  have c : ContinuousOn A (Icc 0 10) := by
    have j := (intervalIntegrable_iff_integrableOn_Icc_of_le z₀).mp f
    rw [←uIcc_of_le z₀] at j ⊢
    exact intervalIntegral.continuousOn_primitive_interval j
  have j {a b : ℝ} (pa : 0 ≤ a) (pb : b ≤ 10) (ab : a ≤ b) :
      IntervalIntegrable A volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc ab (c.mono (Icc_subset_Icc pa pb))
  have mc : (∫ t in (0:ℝ)..u, A (t+h) - A t) ≤ h * A T := by
    rw [intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable_of_Icc pu (shifted c p.le ut))
      (j le_rfl (by linarith) pu),intervalIntegral.integral_comp_add_right,zero_add]
    have l := intervalIntegral.integral_add_adjacent_intervals
      (j le_rfl (by linarith) p.le) (j p.le ut (by linarith))
    have r₀ := intervalIntegral.integral_add_adjacent_intervals
      (j le_rfl (by linarith) pu) (j pu ut (by linarith))
    have n : 0 ≤ ∫ t in (0:ℝ)..h, A t :=
      intervalIntegral.integral_nonneg p.le fun _ k =>
        intervalIntegral.integral_nonneg k.1 fun _ _ => abs_nonneg _
    have b : (∫ t in u..u+h, A t) ≤ h * A T := by
      have g : u ≤ u+h := by linarith
      have x := intervalIntegral.integral_mono_on g (j pu ut g)
        (intervalIntegrable_const (c:=A T)) (fun t ht =>
          intervalIntegral.integral_mono_interval le_rfl (pu.trans ht.1) (ht.2.trans d)
            (ae_of_all _ fun _ => abs_nonneg _) (i (by linarith) ten))
      rw [intervalIntegral.integral_const,smul_eq_mul] at x
      simpa using x
    linarith only [l,r₀,n,b]
  have pt : 0 ≤ T := by linarith
  rw [difference,integral_div,div_le_iff₀ p,←intervalIntegral.integral_of_le pu,
    ←intervalIntegral.integral_of_le pt,mul_comm]
  refine le_trans (intervalIntegral.integral_mono_on pu ?_ ?_ ?_) mc
  · have s := (q.lip m).continuousOn
    exact ContinuousOn.intervalIntegrable_of_Icc pu
      ((s.mono (Icc_subset_Icc_right (by linarith : u ≤ 10))).sub (shifted s p.le ut)).abs
  · exact (ContinuousOn.intervalIntegrable_of_Icc pu (shifted c p.le ut)).sub
      (j le_rfl (by linarith) pu)
  intro t ht
  have ht₁ : t ∈ Icc (0:ℝ) 10 := ⟨ht.1,by linarith [ht.2]⟩
  have ht₂ : t+h ∈ Icc (0:ℝ) 10 := ⟨add_nonneg ht.1 p.le,by linarith [ht.2]⟩
  rw [← (q.law m).primitive t ht₁ _ ht₂]
  unfold A
  rw [intervalIntegral.integral_interval_sub_left (i ht₂.1 ht₂.2) (i ht₁.1 ht₁.2)]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (f:=sectionCurrent r z) (μ:=volume) (show t ≤ t+h from le_add_of_nonneg_right p.le)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
