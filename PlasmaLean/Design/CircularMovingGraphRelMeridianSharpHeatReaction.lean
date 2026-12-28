/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatBalance

/-! # Uniform source and drift estimates on the physical run -/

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

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (v : Spatial.Profiles d par f M N D)

include v in
theorem reactions_bound (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i)
    (pN : 0 ≤ N) (T z t : ℝ) (g : Space) :
    ‖reactions d par f (trial pa pr D T b z α g i) t‖ ≤
      (PhaseMoment.cap D).real univ * N * (sheetArea R * cost) := by
  have j := (trial_regular pa pr pb pα D T z g).1
  have e := fun y h => trial_off pa pr D T b z α g (i:=i) (j:=y) h
  unfold reactions
  simp_rw [source_at v j e t]
  rw [←integral_add_right_eq_self _ g]
  simp_rw [trial_at]
  conv_rhs => rw [← mul_one N]
  refine product_bound (R:=R) pa (masses_pos i) pα pb (T-t) z pN zero_le_one
    (F:=fun x => v.Q i t (x+g)) (G:=fun x p =>
      probe pa (Flux.cap pr) D T b z (masses i) (α i) (t,x,p)) ?_
  filter_upwards with x
  filter_upwards [q_bound v i t (x+g)] with p h
  exact ⟨h,probe_bound pa pr (masses_pos i) pα pb D T z t x p⟩

theorem mixed_bound (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i)
    (D J : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → t ∈ Icc (0:ℝ) 10 → T-t ∈ Ioc (0:ℝ) 1 →
      ∀ {M N : ℝ} {f : ℝ → Space → Cell} {d : Calibrated} {par : Parameters},
      Spatial.Profiles d par f M N D → 0 ≤ M →
      ∀ {E : Space → Values} {ε : ℝ}, Measurable E → Acceleration ε i E J →
      ∀ {r : ℝ}, (∀ x ∉ closedBall (0:Space) r, f t x = 0) →
      ∀ (z : ℝ) (g : Space),
        let φ := trial pa pr D T b z α g i
        let σ := fun j s => α j / s^3
        Integrable (diffusion σ f φ t) →
        ‖(∫ x, motion ε E f φ t x) + ∫ x, diffusion σ f φ t x‖ ≤
          (PhaseMoment.cap D).real univ * (M * (C / √(T-t))) * (sheetArea R * cost) := by
  obtain ⟨C,pC,h⟩ := generator_bound pa pr (masses_pos i) pα D J
  refine ⟨C,pC,?_⟩
  intro t T b pb ht s M N f d par v pm E ε m ac r off z g φ σ ok
  obtain ⟨reg,j⟩ := trial_regular pa pr pb pα D T z g
  have e := fun y h => trial_off pa pr D T b z α g (i:=i) (j:=y) h
  have u : Integrable (motion ε E f φ t) := stream_x v reg j e t m ac off
  rw [← integral_add u ok,← integral_add_right_eq_self _ g]
  let B := probe pa (Flux.cap pr) D T b z (masses i) (α i)
  let G := fun x p => generator B (masses i) (α i) t x p (accel ε i p (E (x+g)))
  have eq (x) : motion ε E f φ t (x+g) + diffusion σ f φ t (x+g) =
      ∫ p, v.f i t (x+g) p * G x p ∂PhaseMoment.cap D :=
    local_sum v pa pr pb pα D T z t ε g x (E (x+g))
  simp_rw [eq]
  refine product_bound (R:=R) pa (masses_pos i) pα pb (T-t) z pm
    (div_nonneg pC (sqrt_nonneg _)) (F:=fun x => v.f i t (x+g)) (G:=G) ?_
  have l : ∀ᵐ x, ∀ p : Space, ‖accel ε i p (E (x+g))‖ ≤ J :=
    (measurePreserving_add_right volume g).quasiMeasurePreserving.ae ac
  filter_upwards [l] with x hx
  filter_upwards [f_bound v i t (x+g),ae_restrict_mem measurableSet_ball] with p hp l
  refine ⟨hp,?_⟩
  rw [Real.norm_eq_abs]
  exact h pb ht s z x p _ (mem_ball_zero_iff.mp l).le (hx p)

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
