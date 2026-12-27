/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneJump

/-! # Shrinking-ball control of the mild equation with angular jumps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


open scoped Interval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T r t s ρ e : ℝ} {cut : ℝ → E →L[ℝ] E}
  {U : ℝ → ℝ → E →ₗᵢ[ℝ] E} {f P S : ℝ → E}

/-- The solution, the averaged post-jump law and the remaining source
are recorded separately. The loss part of the jumps is exponentiated. -/
structure Mild (T ρ : ℝ) (U : ℝ → ℝ → E →ₗᵢ[ℝ] E) (f P S : ℝ → E) : Prop where
  rate : 0 ≤ ρ
  continuous : Continuous f
  gain : Continuous P
  source : Continuous S
  flow : Continuous (fun x : ℝ × ℝ × E => U x.1 x.2.1 x.2.2)
  evolve : ∀ t ∈ Icc 0 T, f t = survival ρ t 0 • U 0 t (f 0) +
    ∫ s in (0:ℝ)..t, survival ρ t s • U s t (ρ • P s + S s)

def distance (cut : ℝ → E →L[ℝ] E) (f : ℝ → E) (r t : ℝ) :=
  ‖cut (r-t) (f t)‖

/-- Only the spatial speed of the flights and fixed-position contractivity
of a jump are used. -/
structure Causal (cut : ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E →ₗᵢ[ℝ] E) : Prop where
  joint : Continuous (fun x : ℝ × E => cut x.1 x.2)
  ball : ∀ r, ∀ s t : ℝ, s ≤ t → ∀ v, ‖cut (r-t) (U s t v)‖ ≤ ‖cut (r-s) v‖

theorem Causal.time (j : Causal cut U) (c : Continuous f) (r : ℝ) :
    Continuous (distance cut f r) :=
  (j.joint.comp ((continuous_const.sub continuous_id).prodMk c)).norm

theorem Mild.gain_bound (m : Mild T ρ U f P S)
    (con : ∀ t ∈ Icc 0 T, distance cut P r t ≤ distance cut f r t)
    (b : Causal cut U) (l : s ≤ t) (p : s ∈ Icc 0 T) :
    ‖cut (r-t) (survival ρ t s • U s t (ρ • P s + S s))‖ ≤
      survival ρ t s * (ρ * distance cut f r s + distance cut S r s) := by
  rw [map_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ survival ρ t s from (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (b.ball r s t l _).trans ?_
  rw [map_add,map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul,Real.norm_of_nonneg m.rate]
  exact mul_le_mul_of_nonneg_left (con s p) m.rate

theorem Mild.control [CompleteSpace E] (m : Mild T ρ U f P S)
    (con : ∀ t ∈ Icc 0 T, distance cut P r t ≤ distance cut f r t)
    (b : Causal cut U) (ht : t ∈ Icc 0 T) :
    distance cut f r t ≤ ‖cut r (f 0)‖ + ∫ s in (0:ℝ)..t, distance cut S r s := by
  refine remove_rate m.rate (b.time m.continuous r).continuousOn (b.time m.source r) ?_ ht
  intro t v
  have w : Continuous (survival ρ t) := by unfold survival; fun_prop
  have j : Continuous (fun s => survival ρ t s • U s t (ρ • P s + S s)) :=
    w.smul (m.flow.comp (continuous_id.prodMk (continuous_const.prodMk
      ((continuous_const.smul m.gain).add m.source))))
  have i := j.intervalIntegrable (μ := volume) 0 t
  unfold distance
  rw [m.evolve t v,map_add,map_smul,← (cut (r-t)).intervalIntegral_comp_comm i]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ survival ρ t 0 from (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa using b.ball r 0 t v.1 (f 0)
  have l : Continuous fun s => survival ρ t s *
      (ρ*distance cut f r s + distance cut S r s) :=
    w.mul ((continuous_const.mul (b.time m.continuous r)).add (b.time m.source r))
  apply intervalIntegral.norm_integral_le_of_norm_le v.1 _ (l.intervalIntegrable ..)
  exact ae_of_all _ fun _ h => m.gain_bound con b h.2 ⟨h.1.le,h.2.trans v.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
