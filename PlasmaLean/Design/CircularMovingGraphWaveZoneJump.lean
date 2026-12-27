/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneCurrent

/-! # Cancellation of the angular jump rate in the cone comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


def survival (ρ t s : ℝ) := exp (ρ*(s-t))

def envelope (e : ℝ) (G : ℝ → ℝ) (t : ℝ) := e+∫ s in (0:ℝ)..t, G s

variable {e t T ρ : ℝ} {G D : ℝ → ℝ}

theorem env_deriv (g : Continuous G) (e t : ℝ) :
    HasDerivAt (envelope e G) (G t) t :=
  (intervalIntegral.integral_hasDerivAt_right (g.intervalIntegrable 0 t)
    g.stronglyMeasurable.stronglyMeasurableAtFilter g.continuousAt).const_add e

theorem env_cont (g : Continuous G) (e : ℝ) : Continuous (envelope e G) :=
  continuous_iff_continuousAt.mpr fun t => (env_deriv g e t).continuousAt

theorem envelope_identity (g : Continuous G) (e ρ t z : ℝ) :
    (∫ s in (0:ℝ)..t, survival ρ t s * (ρ*(envelope e G s+z)+G s)) =
      envelope e G t+z - survival ρ t 0*(e+z) := by
  have d (s : ℝ) : HasDerivAt (fun s => survival ρ t s * (envelope e G s+z))
      (survival ρ t s * (ρ*(envelope e G s+z)+G s)) s := by
    have l := (((hasDerivAt_id' s).sub_const t).const_mul ρ).exp
    unfold survival
    convert l.mul ((env_deriv g e s).add_const z) using 1
    ring
  have c : Continuous fun s => survival ρ t s * (ρ*(envelope e G s+z)+G s) := by
    have j := env_cont g e
    unfold survival
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (c.intervalIntegrable ..)]
  simp [survival,envelope]

/-- The loss shift may diverge in the approximation index. Contractive
angular gains pay exactly for that shift, independently of its size. -/
theorem remove_rate (p : 0 ≤ ρ) (d : ContinuousOn D (Icc 0 T)) (g : Continuous G)
    (q : ∀ t ∈ Icc 0 T, D t ≤ survival ρ t 0 * e +
      ∫ s in (0:ℝ)..t, survival ρ t s * (ρ * D s + G s))
    (ht : t ∈ Icc 0 T) : D t ≤ e + ∫ s in (0:ℝ)..t, G s := by
  obtain ⟨r,h,m⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (d.sub (env_cont g e).continuousOn)
  let z := D r - envelope e G r
  have b (s : ℝ) (i : s ∈ Icc 0 T) : D s ≤ envelope e G s + z := by
    have j : D s - envelope e G s ≤ z := m i
    linarith only [j]
  have c : Continuous (survival ρ r) := by unfold survival; fun_prop
  have y : Continuous fun s => survival ρ r s * (ρ*(envelope e G s+z)+G s) := by
    have v := env_cont g e
    fun_prop
  have y₀ : ContinuousOn (fun s => survival ρ r s * (ρ * D s + G s)) (Icc 0 r) :=
    (c.continuousOn.mul ((continuousOn_const.mul d).add g.continuousOn)).mono
      (Icc_subset_Icc_right h.2)
  have v := intervalIntegral.integral_mono_on h.1 (y₀.intervalIntegrable_of_Icc (μ := volume) h.1)
    (y.intervalIntegrable ..) (fun s i => mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (b s (Icc_subset_Icc_right h.2 i)) p) le_rfl)
      (exp_pos _).le)
  rw [envelope_identity g] at v
  have u : 0 < survival ρ r 0 := exp_pos _
  have z₀ : z ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ u
    have j : D r = envelope e G r + z := by unfold z; ring
    linarith only [q r h,v,j]
  exact (b t ht).trans (add_le_of_nonpos_right z₀)

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
