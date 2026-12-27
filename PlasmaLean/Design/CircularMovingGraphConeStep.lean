/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanar
public import TauCeti.Analysis.ODE.Gronwall.Integrable

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- A countable family avoids choosing representatives separately at
uncountably many scales. -/
def cutoff (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
def scale (n : ℕ) : ℝ := 1 + (n:ℝ)*log 2

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

theorem cutoff_le (n : ℕ) : cutoff n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem log_cutoff (n : ℕ) : log (cutoff n) = 1 - scale n := by
  rw [cutoff,log_inv,log_pow,scale]
  ring

theorem scale_le (n : ℕ) : 1 ≤ scale n := by
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  exact le_add_of_nonneg_right (by positivity)

theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_le n)

variable {g b : ℝ → ℝ} {T : ℝ}
def accum (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, g s

theorem primitive (pt : 0 ≤ T) (ig : IntegrableOn g (Icc 0 T)) :
    ContinuousOn (accum g) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (a := 0) (b := T) (f := g) (μ := volume) (by rwa [uIcc_of_le pt])
  rwa [uIcc_of_le pt] at h

theorem step (ig : IntegrableOn g (Icc 0 T)) {a t : ℝ} (pa : 0 ≤ a) (at' : a ≤ t) (ht : t ≤ T) :
    accum g a + (∫ s in a..t, g s) = accum g t :=
  intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le pa).mpr
      (ig.mono_set (Icc_subset_Icc_right (at'.trans ht))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le at').mpr (ig.mono_set (Icc_subset_Icc pa ht)))

theorem accum_mono (ig : IntegrableOn g (Icc 0 T))
    (pg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ g s) :
    MonotoneOn (accum g) (Icc 0 T) := by
  intro a ha t ht h
  rw [← step ig ha.1 h ht.2]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_ae_restrict h
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.1 ht.2) pg))

theorem small_step (ig : IntegrableOn g (Icc 0 T)) (ib : IntegrableOn b (Icc 0 T))
    (pb : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ b s)
    (diff : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      g s ≤ (scale n*b s)*(accum g s + cutoff n))
    {a t : ℝ} (pa : 0 ≤ a) (at' : a ≤ t) (ht : t ≤ T)
    (za : accum g a = 0) (n : ℕ) :
    accum g t + cutoff n ≤ cutoff n * exp (scale n * (∫ s in a..t, b s)) := by
  let B (s) := scale n*b s
  let u (s) := accum g s + cutoff n
  have sub := Icc_subset_Icc pa ht
  have m : IntegrableOn B (Icc a t) := (ib.mono_set sub).const_mul _
  have p : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ B s :=
    (ae_restrict_of_ae_restrict_of_subset sub pb).mono fun _ h => mul_nonneg (scale_pos n).le h
  have i := m.mul_continuousOn
    (((primitive ((pa.trans at').trans ht) ig).mono sub).add
      (continuousOn_const (c := cutoff n))) isCompact_Icc
  have e (s) (hs : s ∈ Icc a t) : u s ≤ cutoff n + ∫ r in a..s, B r * u r := by
    have l := step ig pa hs.1 (hs.2.trans ht)
    rw [za,zero_add] at l
    unfold u
    rw [add_comm,← l]
    apply add_le_add_right
    apply intervalIntegral.integral_mono_ae_restrict hs.1
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (ig.mono_set (Icc_subset_Icc pa (hs.2.trans ht)))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (i.mono_set (Icc_subset_Icc_right hs.2))
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc pa (hs.2.trans ht)) (diff n)
  have h := TauCeti.le_mul_exp_integral_of_le_add_integral_mul (u := u) m p i
    ((ae_restrict_mem measurableSet_Icc).mono e) (right_mem_Icc.mpr at') (e t (right_mem_Icc.mpr at'))
  unfold B at h
  rw [intervalIntegral.integral_const_mul] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
