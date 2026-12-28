/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceProbe

/-! # Source and kinetic bounds for signed tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

theorem generator_bound {m γ : ℝ} (pm : 0 < m) (pg : 0 < γ) (D J : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → t ∈ Icc (0:ℝ) 10 →
      T-t ∈ Ioc (0:ℝ) 1 → ∀ (z : ℝ) (X p q : Space), ‖p‖ ≤ D → ‖q‖ ≤ J →
      |generator (probe σ T b z m γ) m γ t X p q| ≤
        (closedBall (0:Space) (R+1)).indicator
          (fun x => C / √(T-t) * envelopeAt σ.pa m γ (T-t) b z p (x 1)) X := by
  have l := (isCompact_closedBall (0:Space) (R+1)).prod
    ((isCompact_closedBall (0:Space) D).prod (isCompact_closedBall (0:Space) J))
  obtain ⟨P,hP⟩ := l.exists_bound_of_continuousOn
    (price_continuous σ.xs σ.ps (spread_smooth σ.pa pm γ) σ.pa pm γ).continuousOn
  obtain ⟨K,k,low⟩ := spread_floor σ.pa pm pg D
  refine ⟨|P| * K^4,by positivity,?_⟩
  intro t T b pb ht hs z X p q hp hq
  by_cases h : X ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem h,probe_generator σ ht]
    have m₀ := mem_closedBall_zero_iff.mpr hp
    have g := hP (X,p,q) ⟨h,m₀,mem_closedBall_zero_iff.mpr hq⟩
    have d := variance_pos (spread_pos σ.pa pm pg) pb (T-t) p
    have u := by_price σ pm pg pb (sub_pos.mp hs.1).le z X p q
    rw [mul_div_assoc,mul_assoc |P|]
    exact u.trans (mul_le_mul
      ((le_abs_self _).trans (g.trans (le_abs_self _)))
      (remainder_bound hs.1 hs.2 d k (low p m₀ b _ hs.1.le) _)
      (remainder_nonneg hs.1.le _ _) (abs_nonneg _))
  rw [generator_off σ _ _ _ _ _ _ _ _ h,abs_zero,indicator_of_notMem h]

def trial (T b z : ℝ) (α : Fin 6 → ℝ) (i : Fin 6) : Weight :=
  one i (probe σ T b z (masses i) (α i))

theorem one_regular {B : ℝ × Point → ℝ} (c : ContDiff ℝ 2 B)
    (k : HasCompactSupport B) (i : Fin 6) :
    Test (one i B) ∧ ∀ j, ContDiff ℝ 2 (one i B j) := by
  refine ⟨⟨fun j => (one_smooth c i j).continuous,?_⟩,one_smooth c i⟩
  intro j
  by_cases h : j = i
  · simpa only [one,ite_eq_left h] using k
  apply HasCompactSupport.intro isCompact_empty
  intro y _
  simp [one,h]

theorem trial_regular (pb : 0 < b) (pα : 0 < α i) (T z : ℝ) :
    Test (trial σ T b z α i) ∧ ∀ j, ContDiff ℝ 2 (trial σ T b z α i j) :=
  one_regular (probe_smooth σ pb (masses_pos i) pα T z) (probe_compact σ ..) i

theorem trial_off (T b z : ℝ) (α : Fin 6 → ℝ) {i j : Fin 6} (h : j ≠ i) :
    trial σ T b z α i j = (fun _ => 0) := by simp [trial,one,h]

theorem trial_at (T b z : ℝ) (α : Fin 6 → ℝ) (i : Fin 6) :
    trial σ T b z α i i = probe σ T b z (masses i) (α i) := by simp [trial,one]

theorem reactions_bound (v : Spatial.Profiles d par f M N D)
    (pb : 0 < b) (pα : 0 < α i) (pN : 0 ≤ N) (T z t : ℝ) :
    ‖reactions d par f (trial σ T b z α i) t‖ ≤
      (PhaseMoment.cap D).real univ * N * (sheetArea R * cost) := by
  have j := (trial_regular σ pb pα T z).1
  have e := fun y h => trial_off σ T b z α (i:=i) (j:=y) h
  unfold reactions
  simp_rw [source_at v j e t,trial_at]
  conv_rhs => rw [← mul_one N]
  refine product_bound (R:=R) σ.pa (masses_pos i) pα pb (T-t) z pN zero_le_one
    (F:=v.Q i t) (G:=fun x p => probe σ T b z (masses i) (α i) (t,x,p)) ?_
  filter_upwards with x
  filter_upwards [q_bound v i t x] with p h
  exact ⟨h,probe_bound σ (masses_pos i) pα pb T z t x p⟩


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
