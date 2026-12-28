/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatBound

/-! # Kinetic tests for one species at a translated observation center -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup
variable {τ β c ε P₀ R₀ N Q D C Λ tol ρ γ η width U M T J : ℝ}
    {w : Device τ β} {X : Zone w.a c 1} {Y : Zone w.a c 0.9}
    {par : Parameters} {sens : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol}
    {α : Fin 6 → ℝ} {i : Fin 6}
    {p g : Space}

def one (i : Fin 6) (φ : ℝ × Point → ℝ) : Weight :=
  fun j => if j = i then φ else fun _ => 0

def trial (pa : 0 < a) (pr : 0 < R) (L T b z : ℝ) (α : Fin 6 → ℝ)
    (g : Space) (i : Fin 6) : Weight :=
  offsetTest g (one i (probe pa (Flux.cap pr) L T b z (masses i) (α i)))

theorem probe_compact (pa : 0 < a) (pr : 0 < R) (L T b z m α : ℝ) :
    HasCompactSupport (probe pa (Flux.cap pr) L T b z m α) := by
  apply HasCompactSupport.intro (Spatial.clock.hasCompactSupport.prod
    ((Flux.cap pr).hasCompactSupport.prod (Spatial.bump L).hasCompactSupport))
  intro y h
  by_contra k
  unfold probe packet profile gate at k
  exact h ⟨subset_tsupport _ (left_ne_zero_of_mul k),
    subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul k)),
    subset_tsupport _ (left_ne_zero_of_mul
      (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul k))))⟩

theorem probe_smooth (pa : 0 < a) (pr : 0 < R) (pb : 0 < b)
    {m α : ℝ} (pm : 0 < m) (pα : 0 < α) (L T z : ℝ) :
    ContDiff ℝ 2 (probe pa (Flux.cap pr) L T b z m α) :=
  (Spatial.clock.contDiff.comp contDiff_fst).mul
    (packet_smooth (Flux.cap pr).contDiff (gate_smooth pa L) (spread_smooth pa pm α)
      (normal_smooth pm) (spread_pos pa pm pα) pb T z)

theorem one_smooth {φ : ℝ × Point → ℝ} (c : ContDiff ℝ 2 φ) (i j : Fin 6) :
    ContDiff ℝ 2 (one i φ j) := by
  by_cases h : j = i <;> simp [one,h,c,contDiff_const]

theorem trial_regular (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i)
    (L T z : ℝ) (g : Space) :
    Test (trial pa pr L T b z α g i) ∧ ∀ j, ContDiff ℝ 2 (trial pa pr L T b z α g i j) := by
  have f := probe_smooth pa pr pb (masses_pos i) pα L T z
  refine ⟨offset_test g ⟨fun j => (one_smooth f i j).continuous,?_⟩,fun j => ?_⟩
  · intro j
    by_cases h : j = i
    · simp only [one,ite_eq_left h]
      exact probe_compact pa pr _ _ _ _ _ _
    apply HasCompactSupport.intro isCompact_empty
    intro y _
    simp [one,h]
  exact (one_smooth f i j).comp (show ContDiff ℝ 2
    (fun y : ℝ × Point => (y.1,y.2.1-g,y.2.2)) by fun_prop)

theorem trial_off (pa : 0 < a) (pr : 0 < R) (L T b z : ℝ) (α : Fin 6 → ℝ)
    (g : Space) {i j : Fin 6} (h : j ≠ i) :
    trial pa pr L T b z α g i j = (fun _ => 0) := by
  ext y
  simp [trial,offsetTest,one,h]

theorem trial_at (pa : 0 < a) (pr : 0 < R) (L T b z : ℝ) (α : Fin 6 → ℝ)
    (g : Space) (i : Fin 6) (t : ℝ) (x p : Space) :
    trial pa pr L T b z α g i i (t,x+g,p) =
      probe pa (Flux.cap pr) L T b z (masses i) (α i) (t,x,p) := by
  simp [trial,offsetTest,one]

theorem trial_deriv (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i)
    (L T z : ℝ) (g : Space) (t : ℝ) (x p : Space) :
    fderiv ℝ (trial pa pr L T b z α g i i) (t,x+g,p) =
      fderiv ℝ (probe pa (Flux.cap pr) L T b z (masses i) (α i)) (t,x,p) := by
  have f := probe_smooth pa pr pb (masses_pos i) pα L T z
  rw [trial,translate_deriv (fun j => (one_smooth f i j).of_le (by norm_num))]
  simp [one]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
