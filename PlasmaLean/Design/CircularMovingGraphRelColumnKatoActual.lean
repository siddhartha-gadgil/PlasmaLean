/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoIntegrated
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateInitial

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b R : ℝ} {χ W : ℝ → Y → ℝ} {K : Set Y}

theorem initial_smooth (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6)
    (pa : 0 < a) (pb : 0 < b) : Continuous (averagedStart l r₀ Z i a b) := by
  have h : averagedStart l r₀ Z i a b =
      sweep (Translate.seedProfile l r₀ Z i) (rectangle a b) :=
    funext (Translate.seed_start l r₀ Z i pa pb)
  rw [h]
  exact (sweep_smooth (Translate.seedProfile_local l r₀ Z i)
    (rectangle_smooth _ _) (rectangle_compact pa pb)).continuous

theorem rate_off (α b : ℝ) (F k : Y → ℝ) (x : Y) (z : softRate α b x.2 = 0) (j : Fin 3) :
    spinError F k (softRate α b) j x = 0 := by
  have t : 0 < softRadius b x.2 := by
    apply Real.sqrt_pos.mpr
    by_cases g : x.2 = 0
    · simp [g]
    exact add_pos_of_pos_of_nonneg (by positivity) (smoothTransition.nonneg _)
  have u : α = 0 := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ t.ne')
  subst α
  have h : sweep (weightedPhase (softRate 0 b) F) k = fun _ => 0 := by
    funext y; simp [sweep,weightedPhase,softRate]
  simp [spinError,h,softRate,rotation]

theorem inv_rate (α b : ℝ) :
    Continuous (fun x : Y => (softRate α b x.2)⁻¹) := by
  simp only [softRate,inv_div,softRadius]
  fun_prop

def source (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (a b t : ℝ) (x : Y) :=
  sweep (slice (Q i) t) (rectangle a b) x +
    driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t) x

def error (i : Fin 6) (α a b t : ℝ) :=
  spinError (speciesPhase r i t) (rectangle a b) (softRate α b)

theorem local_law (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : 0 < R) (pα : 0 ≤ α)
    (c : Probe T K χ) (w : ContDiff ℝ 1 (Function.uncurry W)) (s : ∀ t, SpinFree (W t))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let U := averaged r i a b t
    let J := activity r Q i α a b t
    let G := rhs R χ W (source r Q i a b) (fun x => softRate α b x.2) (speciesFlow r i)
      (error r i α a b) t
    Integrable (fun x => χ t x * (n R (U x-W t x) * (J x-dt W t x))) →
    Integrable G →
    (∫ x, χ t x * (n R (U x-W t x) * (J x-dt W t x))) ≤
      (∫ x, phi R (U x-W t x) * acting χ (speciesFlow r i) t x) + ∫ x, G x := by
  intro U J G ij iq
  obtain ⟨me,mb⟩ := signal_meas r
  have d := softRate_smooth α b
  have k : HasCompactSupport (χ t) :=
    HasCompactSupport.of_support_subset_isCompact c.compact fun x hx =>
      by_contra fun l => hx (c.off _ _ l)
  refine space (U := averaged r i a b t) (H := W t) (χ := χ t)
    (ν := fun x => softRate α b x.2) (E := fun z => signalE r (t,z))
    (B := fun z => signalB r (t,z)) (Q := fun x => source r Q i a b t x - dt W t x)
    (J := fun x => J x - dt W t x) (C := error r i α a b t) e i
    (me.comp (measurable_const.prodMk measurable_id)) (mb.comp (measurable_const.prodMk measurable_id))
    (fun z => (signal_bound r t ht z).1) (fun z => (signal_bound r t ht z).2)
    (slice_space c.smooth t) k (c.spin t) (c.sign t ht)
    ((d.of_le (by simp)).comp contDiff_snd) (fun _ => softRate_radial α b)
    (fun x => div_nonneg pα (pow_nonneg (Real.sqrt_nonneg _) _))
    (rate_off α b _ _) p ((averaged_smooth r i pa pb t).of_le (by simp))
    (slice_space w t) (s t) (fun j => (spin_smooth (species_local r i t) (rectangle_smooth _ _)
      (rectangle_compact pa pb) (softRate_bound α pb) d j).of_le (by simp)) ?_ ij iq
  intro x _
  have q := signal_split r i α pa pb t ht (slice (Q i) t) x
  simp only at q
  unfold J activity source error
  simp only [averaged]
  rw [q]
  unfold speciesFlow lineField
  ring

/-- For fixed smoothing widths and smooth radial comparator, no further
energy or solution regularity hypothesis is required. The cost retains
both the transport commutator and the square of the angular commutator. -/
theorem comparison (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (pa : 0 < a) (pb : 0 < b) (p : 0 < R)
    (c : Probe T K χ) (low : ∀ x ∈ K, 2*b ≤ ‖x.2‖)
    (w : ContDiff ℝ 1 (Function.uncurry W)) (s : ∀ t, SpinFree (W t)) :
    Comparison T R χ W (averaged r i a b) (source r Q i a b)
      (fun x => softRate α b x.2) (speciesFlow r i) (error r i α a b)
      (averagedStart l r₀ Z i a b) := by
  have cv := confined_flow r i
  have cf := confined_phase r i
  have m := rectangle_smooth a b
  have k := rectangle_compact pa pb
  have q : Confined T (source r Q i a b) :=
    ((confined_source r src i).smooth m.continuous k).add (cf.drift m k cv)
  exact integrate cv w p (confined_average r i pa pb) (confined_activity r src i α pa pb)
    c q (fun j => cf.spin m k (species_local r i) (softRate_bound α pb)
      (softRate_smooth _ _).continuous j) (inv_rate α b) (initial_smooth _ _ _ _ pa pb)
    (fun x hx => signal_trace r src i law pa pb x (low x hx))
    (local_law r i pa pb p pα c w s)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
