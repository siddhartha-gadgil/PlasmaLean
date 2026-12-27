/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundContinuous

/-! # Global field regularity for bounded volume currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Transport
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Metric
open GraphMetric GraphMetric.PlanarCap RelBackground

variable {Λ ε : ℕ → ℝ} {c : ℕ → Space} {H : Space → Space}
    {k : ℕ → MaxwellGroup.Kernel} {D : ℕ → Bath.Burn.Rel.Flight.Field}

/-- On escaping windows the whole observed field tends to zero, uniformly
in time, even with smoothing radii only bounded by one eventually. -/
theorem incident_escape (m : MemLp H 2 volume) (p : Tendsto Λ atTop atTop)
    (a : Tendsto (fun n => ‖reference Λ c n‖) atTop atTop)
    (dec : Tendsto H (cocompact Space) (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (h : ∀ᶠ n in atTop, ε n ≤ 1)
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) • (H ∘ Dilation.back (Λ n)) b)
    (R : ℝ) : ∀ η > 0, ∀ᶠ n in atTop, ∀ t x, ‖x‖ ≤ R →
      dist 0 ((D n).val t (c n + x)) < η := by
  intro η he
  have e := Metric.tendsto_nhds.mp dec (η/2) (half_pos he)
  rw [← cobounded_eq_cocompact,← comap_norm_atTop,eventually_comap] at e
  obtain ⟨A,j⟩ := eventually_atTop.mp e
  have l := (tendsto_inv_atTop_zero.comp p).norm.mul_const (R+1)
  rw [norm_zero,zero_mul] at l
  filter_upwards [p.eventually (eventually_gt_atTop 0),h,
    a.eventually (eventually_ge_atTop (A+1)),l.eventually (gt_mem_nhds zero_lt_one)]
    with n pn hn q w t x hx
  rw [bg]
  refine lt_of_le_of_lt (background_bound (unit n) hn (scaled_mem pn m) ?_) (half_lt_self he)
  intro b hb
  rw [dist_comm,Function.comp_apply]
  refine (j _ ?_ (Dilation.back (Λ n) b) rfl).le
  have dist' : dist b (c n) ≤ R + 1 := by
    have e := dist_triangle (c n) (c n+x) b
    simp only [show dist (c n) (c n+x) = ‖x‖ by simp] at e
    rw [dist_comm]
    linarith
  have a' : dist (Dilation.back (Λ n) b) (reference Λ c n) < 1 := by
    change dist ((Λ n)⁻¹ • b) ((Λ n)⁻¹ • c n) < 1
    rw [dist_smul₀]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left dist' (norm_nonneg _)) w
  rw [dist_comm,dist_eq_norm] at a'
  change A+1 ≤ ‖reference Λ c n‖ at q
  linarith [norm_sub_norm_le (reference Λ c n) (Dilation.back (Λ n) b)]

theorem Background.escaping (m : MemLp H 2 volume) (p : Tendsto Λ atTop atTop)
    (a : Tendsto (fun n => ‖reference Λ c n‖) atTop atTop)
    (dec : Tendsto H (cocompact Space) (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (thin : Tendsto ε atTop (𝓝 0))
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) • (H ∘ Dilation.back (Λ n)) b)
    (b : Space) (r T : ℝ) : Background D c b r T (fun _ => 0) :=
  uniform (incident_escape m p a dec unit
    ((thin.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le) bg) b r T

theorem Background.escaping_winding {K : Set Space} {N : ℕ} {mount : Fin N → Mount}
    {ρ κ : ℝ} {amp : Fin N → ℝ} (ok : ∀ i, LoopOK K (mount i).line)
    (clear : ∀ i, (mount i).Clear K ρ)
    (p : Tendsto Λ atTop atTop) {z : ℕ → ℕ} (hz : StrictMono z)
    (a : Tendsto (fun n => ‖reference Λ c (z n)‖) atTop atTop)
    (unit : ∀ n, (k n).UnitAt (ε n)) (thin : Tendsto ε atTop (𝓝 0))
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) •
      (volumeField κ (totalCurrent mount ρ amp) ∘ Dilation.back (Λ n)) b)
    (b : Space) (r T : ℝ) : Background (D ∘ z) (c ∘ z) b r T (fun _ => 0) :=
  escaping (Λ:=Λ ∘ z) (k:=k ∘ z) (ε:=ε ∘ z)
    (finite_mem ok clear κ amp) (p.comp hz.tendsto_atTop) a (finite_decay ok clear κ amp)
    (fun n => unit (z n)) (thin.comp hz.tendsto_atTop) (fun n => bg (z n)) b r T

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Transport
