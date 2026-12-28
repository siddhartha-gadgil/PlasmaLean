/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorLocalized

/-! # Uniform comparison of the two kinetic normal generators -/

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


variable {H' : ℝ → Space}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {s : Realization T e M P D Z L d par angle H' l r₀}

variable {C₀ : ℝ}

theorem enlarge_pack {g : Cell} (b : Packed par C L g) (h : C ≤ C₀) :
    Packed par C₀ L g :=
  ⟨b.nonneg.trans h,b.box.mono h,b.fuel,b.support⟩

theorem enlarge_phase {g : Densities} (b : PhaseBox C g) (h : C ≤ C₀) :
    PhaseBox C₀ g :=
  fun i => ⟨(b i).1,fun z p => ⟨((b i).2 z p).1,((b i).2 z p).2.trans h⟩⟩

theorem normal_term_ceiling (d : Calibrated) (par : Parameters) (e M P D T : ℝ)
    (pc : 0 ≤ C₀) (law : Pulse.Sample.Singular L angle) (i : Fin 6) :
    ∃ K ≥ (0:ℝ), ∀ {Z H l r₀}
      (r : Realization T e M P D Z L d par angle H l r₀), r.C ≤ C₀ →
      ∀ h ≤ T, h ≤ 10 → ∀ᵐ z ∂volume.restrict (front h), ‖normalTerm r i z‖ ≤ K := by
  have f : Kinetic.Probe (normalInput L i) :=
    Change.probe_place i (normalSpeed_smooth L i) (normalSpeed_compact L i)
  obtain ⟨V,v,l⟩ := source_probe_bound d par C₀ L pc f
  obtain ⟨U,u,k⟩ := action_probe_bound e (D + drivenEnvelope e M P D T par) par C₀ pc f
    (ν:=fun i p => angle i ‖p‖) law
  refine ⟨U+V,add_nonneg u v,?_⟩
  intro Z H l₀ r₀ r b h ht t
  filter_upwards [ae_restrict_mem (front_meas h),ae_mono (front_le ht) r.solution.bounds.packed,
    ae_mono (front_le ht) (r.solution.fields r.incident)] with z hz a e
  have q := enlarge_pack a b
  rw [normal_term_inside r i t hz]
  exact (norm_add_le _ _).trans (add_le_add (k _ q _ _ e.1 e.2) (l _ q))

theorem normal_trace_ceiling (d : Calibrated) (par : Parameters) (e M P D T : ℝ)
    (pc : 0 ≤ C₀) (law : Pulse.Sample.Singular L angle) (ten : T ≤ 10) :
    ∃ K ≥ (0:ℝ), ∀ {Z H H' l r₀}
      (r : Realization T e M P D Z L d par angle H l r₀)
      (s : Realization T e M P D Z L d par angle H' l r₀),
      r.C ≤ C₀ → s.C ≤ C₀ → CommonExterior r s → Untouched r → Untouched s →
      Launch l L → Launch r₀ L →
      ∀ h ∈ Icc (0:ℝ) T, |normalTrace r h - normalTrace s h| ≤ K*h^2 := by
  choose K p b using normal_term_ceiling d par e M P D T pc law
  refine ⟨∑ i, |charges e i| * ((K i+K i)*2),
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (by have := p i; positivity)),?_⟩
  intro Z H H' l r₀ r s cr cs m u v a c h ht
  rw [normalTrace,normalTrace,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,(m.localized u v a c i ht.2).2,mul_assoc,← Real.norm_eq_abs
    (∫ z in front h, _)]
  have inst : IsFiniteMeasure (volume.restrict (front h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact front_finite h⟩
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_integral_le_of_norm_le_const (C:=K i+K i) ?_).trans ?_
  · filter_upwards [b i r cr h ht.2 (ht.2.trans ten),b i s cs h ht.2 (ht.2.trans ten)]
      with z z₁ z₂
    exact (norm_sub_le _ _).trans (add_le_add z₁ z₂)
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,mul_assoc]
  exact mul_le_mul_of_nonneg_left (front_area ht.1) (add_nonneg (p i) (p i))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
