/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeLimit

/-! # Matching the differentiated tests along one sequence in the wedge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h : ℝ}

namespace Setup
variable (s : Setup r i α R)

include s in
theorem gradient_subsequence {h : ℕ → ℝ} (n : ∀ j, 0 < h j) (a : Tendsto h atTop (𝓝 0)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ x ∂Planar.slab T, |x.2| < x.1 →
      Tendsto (fun j => fderiv ℝ (blur (star r i) (h (z j))) x) atTop
        (𝓝 (fderiv ℝ (star r i) x)) := by
  have k : Tendsto (fun j => (kernel (h j)).rOut) atTop (𝓝 0) := by
    simp_rw [radius (n _)]
    exact a
  have g := s.lip.tendstoInMeasure_fderiv_normed_convolution (ρ:=fun j => kernel (h j))
    (μ:=volume) (isCompact_closedBall (0:ℝ × ℝ) T) k
  obtain ⟨z,m,u⟩ := g.exists_seq_tendsto_ae
  have d : Planar.slab T ≤ volume := Measure.prod_mono Measure.restrict_le_self le_rfl
  refine ⟨z,m,?_⟩
  filter_upwards [ae_mono d ((ae_restrict_iff' measurableSet_closedBall).mp u),
    Line.slab_interior T] with x l t
  intro w
  have j : x ∈ closedBall (0:ℝ × ℝ) T := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos t.1]
    exact max_le t.2.le (w.trans t.2).le
  simpa only [blur,ite_eq_left (n _)] using l j

theorem deriv_limit {h : ℕ → ℝ} (n : ∀ j, 0 < h j) (a : Tendsto h atTop (𝓝 0))
    {x : ℝ × ℝ} (d : DifferentiableAt ℝ (star r i) x)
    (k : Tendsto (fun j => fderiv ℝ (blur (star r i) (h j)) x) atTop
      (𝓝 (fderiv ℝ (star r i) x)))
    (ε : ℝ) {p : Space} (m : 0 < ‖p‖) (u : ‖p‖ ≤ R) (v : ℝ × ℝ) (V : Space) :
    Tendsto (fun j => fderiv ℝ (s.zeta ε (h j)) (x,p) (v,V)) atTop
      (𝓝 (fderiv ℝ (s.zeta ε 0) (x,p) (v,V))) := by
  have g : Continuous (fun y : Space × ((ℝ × ℝ) →L[ℝ] Space) =>
      Compensated.drift ε s.cut.H y.1 p (y.2 v) V) := by
    unfold Compensated.drift Compensated.dg Compensated.g
    fun_prop
  have w := u.trans s.cap
  have e (j : ℕ) : DifferentiableAt ℝ (blur (star r i) (h j)) x :=
    (blur_smooth s.lip (n j)).differentiable (by simp) _
  have l := ((blur_uniform s.lip).tendsto_at x).comp (tendsto_nhdsWithin_iff.mpr
    ⟨a,Eventually.of_forall n⟩)
  unfold zeta
  rw [blur_zero,probe_deriv s.cut d m w]
  have t := (g.tendsto (star r i x,fderiv ℝ (star r i) x)).comp (l.prodMk_nhds k)
  refine t.congr' ?_
  filter_upwards with j
  rw [probe_deriv s.cut (e j) m w]
  rfl

theorem applied_limit {h : ℕ → ℝ} (n : ∀ j, 0 < h j) (a : Tendsto h atTop (𝓝 0)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ x ∂Planar.slab T, |x.2| < x.1 →
      ∀ ε : ℝ, ∀ p : Space, 0 < ‖p‖ → ‖p‖ ≤ R →
      Tendsto (fun j => applied r i (s.zeta ε (h (z j))) x p) atTop
        (𝓝 (applied r i (s.zeta ε 0) x p)) := by
  obtain ⟨z,m,g⟩ := s.gradient_subsequence n a
  refine ⟨z,m,?_⟩
  filter_upwards [g,s.star_diff] with x k d
  intro t ε p u l
  have e := s.deriv_limit (h:=h ∘ z) (fun j => n _) (a.comp m.tendsto_atTop)
    d (k t) ε u l (1,Kinetic.velocity (i,p) 2) (chargeForce r i x p)
  have w := (s.lap_limit ε x p).comp (tendsto_nhdsWithin_iff.mpr
    ⟨a.comp m.tendsto_atTop,Eventually.of_forall fun _ => n _⟩)
  exact e.add (w.const_mul (angle i ‖p‖))

end Setup

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
