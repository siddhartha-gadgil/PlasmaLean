/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutFluxRate

/-! # The signed weak surface flux as a physical pulse rate -/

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
namespace Cuts


open scoped NNReal
variable {D W : Set Space} {M H : ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- The integrated normal flux is measured by smooth inner transitions.
The trace approximation is uniform over both time endpoints. -/
def Trace (D : Set Space) (J : ℝ → Space → Space) (p : PulseRate H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Space → ℝ,
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
    (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∫ x in D, |1-g x|) < ε ∧
    IntervalIntegrable (testFlux g J) volume 0 H ∧
    ∀ s ∈ Icc (0:ℝ) H, ∀ t ∈ Icc (0:ℝ) H,
      |(∫ u in s..t, p.rate u) + ∫ u in s..t, testFlux g J u| < ε

theorem Balance.lipschitz (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W) :
    ∃ K : ℝ≥0, LipschitzOnWith K (exported D ρ S) (Icc 0 H) := by
  obtain ⟨C,pc,a⟩ := cut_tests d
  have pm := h.pos
  refine ⟨⟨M*(4*C),by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ M * (4*C) * |t-s|
  let A := (2+|t-s|)*M*C
  have lim : Tendsto (fun r : ℝ => A*r + M*(4*C)*|t-s|) (𝓝[>] 0)
      (𝓝 (M*(4*C)*|t-s|)) := by
    have c : Continuous (fun r : ℝ => A*r + M*(4*C)*|t-s|) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  obtain ⟨g,c,k,u,v,z,w⟩ := a r hr
  have e := (h.approx d sub c k u v hs ht).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w pm) (by positivity))
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (f := testFlux g J)
    (a := s) (b := t) (C := M*(4*C)) (by
      intro x hx
      have m := uIcc_subset_Icc hs ht (Ioc_subset_Icc_self hx)
      exact (flux_bound d ((h.flux _ m).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
        c u).trans (mul_le_mul_of_nonneg_left z pm))
  rw [Real.norm_eq_abs] at b
  dsimp only [A]
  rw [abs_le] at b e ⊢
  constructor <;> linarith


theorem Balance.trace (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W)
    (p : PulseRate H) (e : ∀ t ∈ Icc (0:ℝ) H, p.total t = exported D ρ S t) :
    Trace D J p := by
  obtain ⟨C,pc,a⟩ := cut_tests d
  intro ε pe
  have pm := h.pos
  have ph := h.duration
  let K := (2+H)*M*C+C+1
  have pk : 0 < K := by unfold K; positivity
  let r := min 1 (ε/(2*K))
  have pr : 0 < r := by unfold r; positivity
  have lt : K*r < ε := by
    have q := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
      (show r ≤ ε/(2*K) from min_le_right _ _)
    linarith
  obtain ⟨g,c,k,u,v,_,w⟩ := a r ⟨pr,min_le_left _ _⟩
  refine ⟨g,c,k,u,v,w.trans_lt (lt_of_le_of_lt ?_ lt),(h.weak _ c k (u.trans sub)).1,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (by unfold K; linarith [show 0 ≤ (2+H)*M*C by positivity]) pr.le
  intro s hs t ht
  have i (x) (hx : x ∈ Icc (0:ℝ) H) : IntervalIntegrable p.rate volume 0 x :=
    p.integrable.mono_set (by rw [uIcc_of_le ph]; exact uIcc_subset_Icc ⟨le_rfl,ph⟩ hx)
  rw [← intervalIntegral.integral_interval_sub_left (i t ht) (i s hs)]
  change |p.total t - p.total s + _| < ε
  rw [e t ht,e s hs]
  have b : |t-s| ≤ H := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  apply lt_of_le_of_lt (h.approx d sub c k u v hs ht)
  refine lt_of_le_of_lt ?_ lt
  calc
    _ ≤ (2+H)*(M*(C*r)) := by
      have nn : 0 ≤ ∫ x in D, |1-g x| := integral_nonneg fun _ => abs_nonneg _
      gcongr
    _ ≤ K*r := by unfold K; linarith [mul_pos pc pr]

/-- Signed outward normal flux on a sharp cut, without a classical trace
hypothesis for J. Its integral gives the correct balance at every prefix. -/
theorem Balance.rate (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W) :
    ∃ p : PulseRate H, Trace D J p ∧
      IntervalIntegrable (mass D S) volume 0 H ∧
      ∀ t ∈ Icc (0:ℝ) H,
        mass D ρ t = mass D ρ 0 + (∫ u in (0:ℝ)..t, mass D S u) - p.total t := by
  obtain ⟨K,lip⟩ := h.lipschitz d sub
  have ac (t) (ht : t ∈ Icc (0:ℝ) H) :
      AbsolutelyContinuousOnInterval (exported D ρ S) 0 t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    exact lip.mono (uIcc_subset_Icc ⟨le_rfl,h.duration⟩ ht)
  let p : PulseRate H :=
    ⟨deriv (exported D ρ S),(ac H ⟨h.duration,le_rfl⟩).intervalIntegrable_deriv⟩
  have e (t) (ht : t ∈ Icc (0:ℝ) H) : p.total t = exported D ρ S t := by
    have z : exported D ρ S 0 = 0 := by simp [exported]
    exact (ac t ht).integral_deriv_eq_sub.trans (by rw [z,sub_zero])
  refine ⟨p,h.trace d sub p e,h.source_int d sub ⟨le_rfl,h.duration⟩ ⟨h.duration,le_rfl⟩,?_⟩
  intro t ht
  rw [e t ht,exported]
  ring


/-- One weak balance on the vessel supplies a coherent family of prefix
ledgers on the dilated cuts, including the initially empty observation collar. -/
theorem Observes.rates {A O B E : Set Space} {c C L : ℝ} {U : ℝ → Set Space}
    (n : Observes A O W B c C L E U)
    (h : Balance (Dilation.back L ⁻¹' W) H M ρ S J) :
    ∃ p : ℝ → PulseRate H, ∀ r ∈ Icc (0:ℝ) 1,
      Trace (U r) J (p r) ∧ IntervalIntegrable (mass (U r) S) volume 0 H ∧
      ∀ t ∈ Icc (0:ℝ) H,
        mass (U r) ρ t = mass (U r) ρ 0 +
          (∫ u in (0:ℝ)..t, mass (U r) S u) - (p r).total t := by
  suffices a : ∀ r : ℝ, ∃ p : PulseRate H, r ∈ Icc (0:ℝ) 1 →
      Trace (U r) J p ∧ IntervalIntegrable (mass (U r) S) volume 0 H ∧
      ∀ t ∈ Icc (0:ℝ) H, mass (U r) ρ t = mass (U r) ρ 0 +
        (∫ u in (0:ℝ)..t, mass (U r) S u) - p.total t by
    choose p q using a
    exact ⟨p,q⟩
  intro r
  by_cases hr : r ∈ Icc (0:ℝ) 1
  · have sub := (n.cuts.mono hr (right_mem_Icc.mpr zero_le_one) hr.2).trans
      (n.cuts.last.subset.trans (subset_closure.trans n.wall))
    obtain ⟨p,hp⟩ := h.rate (n.cuts.reg _ hr) sub
    exact ⟨p,fun _ => hp⟩
  exact ⟨PulseRate.const H 0,fun g => (hr g).elim⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
