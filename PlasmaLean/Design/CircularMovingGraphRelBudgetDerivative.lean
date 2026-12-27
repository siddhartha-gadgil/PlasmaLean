/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetSource

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r

theorem rates {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) :
    ∃ g j : ℝ → ℝ, Continuous g ∧ Continuous j ∧ ∀ t ∈ Icc 0 T,
      g t = moment φ t (a.net h δ t (f t)) ∧
      j t = moment (stream m q (E k p u) (B k p D u) φ) t (f t) := by
  obtain ⟨ψ,d,s,w⟩ := r.cut c
  exact ⟨_,_,Test.continuous_moment (φ := ψ) ⟨fun i => (d i).continuous,s⟩ r.net_cont,
    (stream_test m q (E k p u) (B k p D u) d s pm).continuous_moment
      r.evolution.equation.cont,fun t ht => (w t ht).2⟩

theorem derivative {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => moment φ v (f v))
      (moment φ t (a.net h δ t (f t)) +
        moment (stream m q (E k p u) (B k p D u) φ) t (f t)) (Icc 0 T) t := by
  obtain ⟨g,j,d,s,w⟩ := r.rates c
  have e (v) (hv : v ∈ Icc 0 T) : moment φ v (f v) =
      moment φ 0 x₀ + (∫ y in (0:ℝ)..v, g y) + ∫ y in (0:ℝ)..v, j y := by
    have h : uIcc 0 v ⊆ Icc 0 T := by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2
    rw [r.test_identity c hv,intervalIntegral.integral_congr (fun y hy => (w y (h hy)).1),
      intervalIntegral.integral_congr (fun y hy => (w y (h hy)).2)]
  rw [← (w t ht).1,← (w t ht).2]
  exact (((intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable 0 t) d.stronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt).const_add (moment φ 0 x₀)).add
    (intervalIntegral.integral_hasDerivAt_right (s.intervalIntegrable 0 t) s.stronglyMeasurable.stronglyMeasurableAtFilter s.continuousAt)).hasDerivWithinAt.congr e (e t ht)

theorem energy_derivative {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => ‖u (projIcc 0 T p v)‖^2/2 + moment (energy m) v (f v))
      (moment (energy m) t (a.spatial t (f t) - ρ • f t)) (Icc 0 T) t := by
  obtain ⟨g,j,d,s,w⟩ := r.rates (smooth_energy m pm)
  have l (v) (hv : v ∈ Icc 0 T) : g v =
      moment (energy m) v (a.spatial v (f v) - ρ • f v) :=
    (w v hv).1.trans (r.radial_source (fun i => (smooth_energy m pm i).continuous)
      (fun _ _ _ _ _ e => by simp [energy,Collision.H,e]) hv)
  have e (v) (hv : v ∈ Icc 0 T) : ‖u (projIcc 0 T p v)‖^2/2 + moment (energy m) v (f v) =
      ‖u₀‖^2/2 + moment (energy m) 0 x₀ + ∫ y in (0:ℝ)..v, g y := by
    have h : uIcc 0 v ⊆ Icc 0 T := by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2
    rw [projIcc_of_mem p hv,intervalIntegral.integral_congr (fun y hy => l y (h hy))]
    exact r.energy_reaction ⟨v,hv⟩
  rw [← l t ht]
  exact ((intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable 0 t) d.stronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt).const_add (‖u₀‖^2/2 + moment (energy m) 0 x₀)).hasDerivWithinAt.congr
    e (e t ht)

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
