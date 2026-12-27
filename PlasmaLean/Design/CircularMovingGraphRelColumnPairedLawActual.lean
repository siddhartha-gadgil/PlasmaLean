/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedLaw

/-! # Fixed-width paired balance for realized planar solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction Planar

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b : ℝ} {R : Y → ℝ}
    {W W' : ℝ → Y × Y → ℝ} {K : Set (Y × Y)}

def pairedTerms (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b η : ℝ)
    (R : Y → ℝ) (W W' : ℝ → Y × Y → ℝ) (t : ℝ) :=
  let F := speciesPhase r i t
  let k := rectangle a b
  let V := speciesFlow r i t
  let N := softRate α b
  pairedSpace η (W t) (W' t) R (fun x => N x.2) (averaged r i a b t) V
    (sweep (slice (Q i) t) k) (driftError F k V) (spinError F k N)

private theorem int_time (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b) (η : ℝ)
    (c : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y)
    (w : Continuous (Function.uncurry W)) (j : Continuous (Function.uncurry W'))
    (k : IsCompact K) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W t x = 0 ∧ W' t x = 0)
    {t : ℝ} (h : t ∈ Icc 0 T) :
    Integrable (pairedTime (averaged r i a b) (activity r Q i α a b) η R W W' t) := by
  have u := confined_paired (confined_average r i pa pb) (confined_activity r src i α pa pb)
    η c.continuous p (.joint_cont w) (.joint_cont j)
  let F := pairedTime (averaged r i a b) (activity r Q i α a b) η R W W' t
  have fk : Function.support F ⊆ K := by
    intro x h₁
    by_contra hx
    obtain ⟨o,a⟩ := off t h x hx
    exact h₁ (by simp [F,pairedTime,o,a])
  have it : Integrable F := by
    obtain ⟨B,_,l⟩ := u.bound k
    rw [← integrableOn_iff_integrable_of_support_subset fk]
    exact IntegrableOn.of_bound k.measure_lt_top
      u.meas.of_uncurry_left.aestronglyMeasurable B
      ((ae_restrict_mem k.measurableSet).mono (l t h))
  exact it

theorem space_paired (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b) (η : ℝ)
    (c : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (q : SpinFree R)
    (w : Continuous (Function.uncurry W)) (j : Continuous (Function.uncurry W'))
    (k : IsCompact K) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W t x = 0 ∧ W' t x = 0)
    {t : ℝ} (h : t ∈ Icc 0 T) (s : ContDiff ℝ ∞ (W t)) :
    Integrable (pairedTerms r Q i α a b η R W W' t) ∧
    (∫ x, pairedTime (averaged r i a b) (activity r Q i α a b) η R W W' t x) =
      ∫ x, pairedTerms r Q i α a b η R W W' t x := by
  have it := int_time r src i α pa pb η c p w j k off h
  have kw : HasCompactSupport (W t) :=
    HasCompactSupport.intro k (fun x o => (off t h x o).1)
  obtain ⟨me,mb⟩ := signal_meas r
  have ee : Measurable (fun z => signalE r (t,z)) := me.comp (measurable_const (a:=t) |>.prodMk measurable_id)
  have be : Measurable (fun z => signalB r (t,z)) := mb.comp (measurable_const (a:=t) |>.prodMk measurable_id)
  have l := fun z => (signal_bound r t h z).1
  have y := fun z => (signal_bound r t h z).2
  refine transfer_balance (W:=W t) (W':=W' t) (R:=R) (U:=averaged r i a b t)
    (C:=spinError (speciesPhase r i t) (rectangle a b) (softRate α b))
    (ν:=fun x => softRate α b x.2) (V:=speciesFlow r i t) (J:=activity r Q i α a b t)
    (Q:=sweep (slice (Q i) t) (rectangle a b))
    (E:=driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t))
    η s kw c p q ?_ ?_ ?_ ?_ ?_ ?_ (velocity_bound e i l y) ?_ ?_
  · exact averaged_smooth r i pa pb t
  · exact fun j => spin_smooth (species_local r i t) (rectangle_smooth _ _)
      (rectangle_compact pa pb) (softRate_bound α pb) (softRate_smooth _ _) j
  · exact (softRate_smooth α b).comp contDiff_snd
  · exact fun _ => softRate_radial α b
  · unfold speciesFlow lineField
    exact velocity_conservative e i (E:=fun z => signalE r (t,z)) (B:=fun z => signalB r (t,z)) ee be l y
  · unfold speciesFlow lineField
    exact velocity_meas e i (E:=fun z => signalE r (t,z)) (B:=fun z => signalB r (t,z)) ee be
  · exact signal_split r i α pa pb t h (slice (Q i) t)
  · exact it

/-- Exact paired entropy balance for the realized system. All widths are fixed,
and the moving test is supported outside both omitted momentum cores. -/
theorem realized_paired (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (η : ℝ)
    (c : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (q : SpinFree R)
    (w : Continuous (Function.uncurry W)) (j : Continuous (Function.uncurry W'))
    (k : IsCompact K) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W t x = 0 ∧ W' t x = 0)
    (dw : ∀ x t, HasDerivAt (fun s => W s x) (W' t x) t)
    (z : ∀ x, W T x = 0)
    (low : ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 ∨ W' t x ≠ 0 →
      2*b ≤ min ‖x.1.2‖ ‖x.2.2‖)
    (s : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (W t)) :
    Integrated T (pairedTerms r Q i α a b η R W W')
      (fun x => W 0 x * phi (R x.1) (increment η (averagedStart l r₀ Z i a b) x)) := by
  have h := time_paired r src i law pa pb η c.continuous p w j k off dw z low
  have l : (fun t => ∫ x, pairedTime (averaged r i a b) (activity r Q i α a b) η R W W' t x)
      =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => ∫ x, pairedTerms r Q i α a b η R W W' t x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have d := Ioc_subset_Icc_self ht
    exact (space_paired r src i α pa pb η c p q w j k off d (s t d)).2
  exact ⟨h.start,h.time.congr l,(integral_congr_ae l.symm).trans h.law⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
