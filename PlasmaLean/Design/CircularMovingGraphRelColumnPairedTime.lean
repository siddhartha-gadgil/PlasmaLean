/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedSquare
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedDrift

/-! # Time integration of paired entropy for realized smoothed traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction Planar

variable {T : ℝ} {f g : ℝ → Y → ℝ} {R : Y → ℝ} {W W' : ℝ → Y × Y → ℝ}

theorem Confined.joint_cont {V : ℝ → Y × Y → ℝ}
    (h : Continuous (Function.uncurry V)) : Confined T V :=
  ⟨h.measurable, fun _ k => ⟨_,(isCompact_Icc.prod k).image h,fun t a x b =>
    mem_image_of_mem _ (show (t,x) ∈ Icc (0:ℝ) T ×ˢ _ from ⟨a,b⟩)⟩⟩

theorem Confined.increment_pair (h : Confined T f) (η : ℝ) :
    Confined T (fun t => increment η (f t)) :=
  ((h.pull continuous_snd).sub (h.pull continuous_fst)).through (continuous_id.div_const η)

theorem Confined.radial_scale {D : ℝ → Y × Y → ℝ} (h : Confined T D)
    (c : Continuous R) (p : ∀ y, 0 < R y) {ψ : ℝ → ℝ → ℝ}
    (s : ∀ {r}, 0 < r → ∀ d, ContDiffAt ℝ ∞ (Function.uncurry ψ) (r,d)) :
    Confined T (fun t x => ψ (R x.1) (D t x)) := by
  have a : Continuous (fun z : Y × ℝ => ψ (R z.1) z.2) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (s (p z.1) z.2).continuousAt.comp
      (f:=fun y : Y × ℝ => (R y.1,y.2)) ((c.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact ((Confined.spatial continuous_fst).pair h).through a

def pairedTime (f g : ℝ → Y → ℝ) (η : ℝ) (R : Y → ℝ)
    (W W' : ℝ → Y × Y → ℝ) (t : ℝ) (x : Y × Y) :=
  W' t x * phi (R x.1) (increment η (f t) x) +
    W t x * n (R x.1) (increment η (f t) x) * increment η (g t) x

theorem confined_paired (a : Confined T f) (b : Confined T g) (η : ℝ)
    (c : Continuous R) (p : ∀ y, 0 < R y)
    (w : Confined T W) (j : Confined T W') :
    Confined T (pairedTime f g η R W W') := by
  have d := a.increment_pair η
  exact (j.mul (d.radial_scale c p phi_smooth)).add
    ((w.mul (d.radial_scale c p n_smooth)).mul (b.increment_pair η))

variable {K : Set (Y × Y)} {startValue : Y → ℝ}

theorem integrated_paired (a : Confined T f) (b : Confined T g) (η : ℝ)
    (c : Continuous R) (p : ∀ y, 0 < R y)
    (w : Confined T W) (j : Confined T W') (k : IsCompact K)
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W t x = 0 ∧ W' t x = 0)
    (d : ∀ x t, HasDerivAt (fun s => W s x) (W' t x) t)
    (cj : ∀ x, Continuous (fun t => W' t x)) (z : ∀ x, W T x = 0)
    (l : ∀ x, (∃ t ∈ Icc 0 T, W t x ≠ 0 ∨ W' t x ≠ 0) →
      Trace T (startValue x.1) (fun t => f t x.1) (fun t => g t x.1) ∧
      Trace T (startValue x.2) (fun t => f t x.2) (fun t => g t x.2))
    (pt : 0 ≤ T) :
    Integrated T (pairedTime f g η R W W')
      (fun x => W 0 x * phi (R x.1) (increment η startValue x)) := by
  apply (confined_paired a b η c p w j).integrate k
  · intro t h x hx
    obtain ⟨i,o⟩ := off t h x hx
    simp [pairedTime,i,o]
  intro x
  by_cases h : ∃ t ∈ Icc 0 T, W t x ≠ 0 ∨ W' t x ≠ 0
  · obtain ⟨l₁,l₂⟩ := l x h
    have e : deriv (fun t => W t x) = fun t => W' t x :=
      funext fun t => (d x t).deriv
    have cw : ContDiff ℝ 1 (fun t => W t x) :=
      contDiff_one_iff_deriv.mpr ⟨fun t => (d x t).differentiableAt,e.symm ▸ cj x⟩
    have v := (l₁.entropy l₂ cw (z x) (p x.1) η).2
    rw [e] at v
    simpa only [pairedTime,increment,mul_assoc] using v
  push Not at h
  have e : (∫ t in Ioc 0 T, pairedTime f g η R W W' t x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    obtain ⟨i,o⟩ := h t (Ioc_subset_Icc_self ht)
    simp [pairedTime,i,o]
  simp [e,(h 0 ⟨le_rfl,pt⟩).1]

variable {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b : ℝ}

/-- The time derivative of the two-point weighted entropy includes the moving
weight. The rate law is needed only off the two omitted momentum cores. -/
theorem time_paired (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (η : ℝ)
    (c : Continuous R) (p : ∀ y, 0 < R y)
    (w : Continuous (Function.uncurry W)) (j : Continuous (Function.uncurry W'))
    (k : IsCompact K) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W t x = 0 ∧ W' t x = 0)
    (dw : ∀ x t, HasDerivAt (fun s => W s x) (W' t x) t)
    (z : ∀ x, W T x = 0)
    (low : ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 ∨ W' t x ≠ 0 →
      2*b ≤ min ‖x.1.2‖ ‖x.2.2‖) :
    Integrated T (pairedTime (averaged r i a b) (activity r Q i α a b) η R W W')
      (fun x => W 0 x * phi (R x.1) (increment η (averagedStart l r₀ Z i a b) x)) := by
  refine integrated_paired (confined_average r i pa pb) (confined_activity r src i α pa pb)
    η c p (.joint_cont w) (.joint_cont j) k off dw
    (fun x => j.comp (continuous_id.prodMk (continuous_const (y:=x)))) z ?_ r.pt.le
  rintro x ⟨t,h,y⟩
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp (low t h x y)
  exact ⟨signal_trace r src i law pa pb x.1 l₁,signal_trace r src i law pa pb x.2 l₂⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
