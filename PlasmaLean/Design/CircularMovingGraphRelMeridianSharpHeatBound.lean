/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatCoefficients

/-! # A time-integrable majorant uniform in the observation width -/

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


variable {m α T J : ℝ} {X p q : Space}

def envelopeAt (pa : 0 < a) (m α s b z : ℝ) (p : Space) (y : ℝ) :=
  envelope (variance (spread pa m α) s b p) (shift (normal m) s (y-z) p)

theorem mask_bound (pr : 0 < R) (X : Space) : |Flux.cap pr X| ≤ 1 := by
  rw [abs_of_nonneg (Flux.cap pr).nonneg]
  exact (Flux.cap pr).le_one

theorem probe_off (pa : 0 < a) (pr : 0 < R)
    (m α t T b z L : ℝ) (p : Space) (h : X ∉ closedBall (0:Space) (R+1)) :
    probe pa (Flux.cap pr) L T b z m α (t,X,p) = 0 := by
  have l : (Flux.cap pr).rOut ≤ dist X 0 := (lt_of_not_ge h).le
  rw [probe,packet,(Flux.cap pr).zero_of_le_dist l,zero_mul,mul_zero]

theorem generator_off (pa : 0 < a) (pr : 0 < R)
    (m α t T b z L : ℝ) (p q : Space) (h : X ∉ closedBall (0:Space) (R+1)) :
    generator (probe pa (Flux.cap pr) L T b z m α) m α t X p q = 0 := by
  have f : probe pa (Flux.cap pr) L T b z m α =ᶠ[𝓝 (t,X,p)] (fun _ => 0) := by
    have c : Continuous (fun y : ℝ × Point => y.2.1) := continuous_snd.fst
    filter_upwards [(c.tendsto (t,X,p)).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds h)] with u hu
    exact probe_off pa pr _ _ _ _ _ _ _ _ hu
  rw [generator,f.fderiv_eq]
  have j : (fun v => probe pa (Flux.cap pr) L T b z m α (t,X,v)) = (fun _ => 0) :=
    funext fun _ => probe_off pa pr _ _ _ _ _ _ _ _ h
  rw [j]
  simp [Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]

/-- The x₁ integral of the envelope is independent of the width and
momentum. All dependence on the lag s is in the integrable factor 1/√s. -/
theorem generator_bound (pa : 0 < a) (pr : 0 < R) (pm : 0 < m)
    (pα : 0 < α) (L J : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → t ∈ Icc (0:ℝ) 10 →
      T-t ∈ Ioc (0:ℝ) 1 → ∀ (z : ℝ) (X p q : Space), ‖p‖ ≤ L → ‖q‖ ≤ J →
      |generator (probe pa (Flux.cap pr) L T b z m α) m α t X p q| ≤
        (closedBall (0:Space) (R+1)).indicator
          (fun x => C / √(T-t) * envelopeAt pa m α (T-t) b z p (x 1)) X := by
  have c : ContDiff ℝ ∞ (Flux.cap pr) := (Flux.cap pr).contDiff
  have l := (isCompact_closedBall (0:Space) (R+1)).prod
    ((isCompact_closedBall (0:Space) L).prod (isCompact_closedBall (0:Space) J))
  obtain ⟨P,hP⟩ := l.exists_bound_of_continuousOn
    (price_continuous c (gate_smooth pa L) (spread_smooth pa pm α) pa pm α).continuousOn
  obtain ⟨K,k,low⟩ := spread_floor pa pm pα L
  refine ⟨|P| * K^4,by positivity,?_⟩
  intro t T b pb ht hs z X p q hp hq
  by_cases h : X ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem h,probe_generator pa _ ht]
    have m₀ := mem_closedBall_zero_iff.mpr hp
    have g := hP (X,p,q) ⟨h,m₀,mem_closedBall_zero_iff.mpr hq⟩
    have d := variance_pos (spread_pos pa pm pα) pb (T-t) p
    have u := by_price pa c pm pα pb (sub_pos.mp hs.1).le L z X p q
    rw [mul_div_assoc,mul_assoc |P|]
    exact u.trans (mul_le_mul
      ((le_abs_self _).trans (g.trans (le_abs_self _)))
      (remainder_bound hs.1 hs.2 d k (low p m₀ b _ hs.1.le) _)
      (remainder_nonneg hs.1.le _ _) (abs_nonneg _))
  rw [generator_off pa pr _ _ _ _ _ _ _ _ _ h,abs_zero,indicator_of_notMem h]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
