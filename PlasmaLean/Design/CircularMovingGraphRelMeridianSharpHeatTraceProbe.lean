/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDetector

/-! # Signed Gaussian tests and their uniform estimates -/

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


open Bath
variable {m γ T : ℝ} {p X q : Space}

variable (σ : Detector a R)

def probe (T b z m γ : ℝ) (a : ℝ × Point) :=
  Spatial.clock a.1 * packet σ.ψ σ.W (spread σ.pa m γ) (normal m) T b z a

theorem probe_smooth (pb : 0 < b) (pm : 0 < m) (pg : 0 < γ) (T z : ℝ) :
    ContDiff ℝ 2 (probe σ T b z m γ) :=
  (Spatial.clock.contDiff.comp contDiff_fst).mul
    (packet_smooth σ.xs σ.ps (spread_smooth σ.pa pm γ)
      (normal_smooth pm) (spread_pos σ.pa pm pg) pb T z)

theorem probe_compact (T b z m γ : ℝ) : HasCompactSupport (probe σ T b z m γ) := by
  apply HasCompactSupport.intro (Spatial.clock.hasCompactSupport.prod
    ((isCompact_closedBall (0:Space) (R+1)).prod σ.compact))
  intro y h
  by_contra k
  unfold probe packet profile at k
  have q := right_ne_zero_of_mul k
  exact h ⟨subset_tsupport _ (left_ne_zero_of_mul k),
    by_contra (fun u => left_ne_zero_of_mul q (σ.support _ u)),
    subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul q))⟩

theorem probe_generator (ht : t ∈ Icc (0:ℝ) 10) (T b z m γ : ℝ) (X p q : Space) :
    generator (probe σ T b z m γ) m γ t X p q =
      generator (packet σ.ψ σ.W (spread σ.pa m γ) (normal m) T b z) m γ t X p q := by
  let g := packet σ.ψ σ.W (spread σ.pa m γ) (normal m) T b z
  have e : probe σ T b z m γ =ᶠ[𝓝 (t,X,p)] g := by
    filter_upwards [((continuous_fst : Continuous (@Prod.fst ℝ Point)).tendsto
      (t,X,p)).eventually (clock ht)] with w hw
    rw [probe,hw,one_mul]
  rw [generator,generator,e.fderiv_eq]
  simp only [probe,(clock ht).self_of_nhds,one_mul,g]

theorem probe_off (m γ t T b z : ℝ) (p : Space) (h : X ∉ closedBall (0:Space) (R+1)) :
    probe σ T b z m γ (t,X,p) = 0 := by
  rw [probe,packet,σ.support X h,zero_mul,mul_zero]

theorem generator_off (m γ t T b z : ℝ) (p q : Space) (h : X ∉ closedBall (0:Space) (R+1)) :
    generator (probe σ T b z m γ) m γ t X p q = 0 := by
  have f : probe σ T b z m γ =ᶠ[𝓝 (t,X,p)] (fun _ => 0) := by
    have c : Continuous (fun y : ℝ × Point => y.2.1) := continuous_snd.fst
    filter_upwards [(c.tendsto (t,X,p)).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds h)] with u hu
    exact probe_off σ _ _ _ _ _ _ _ hu
  rw [generator,f.fderiv_eq]
  have j : (fun v => probe σ T b z m γ (t,X,v)) = (fun _ => 0) :=
    funext fun _ => probe_off σ _ _ _ _ _ _ _ h
  rw [j]
  simp [AngleTest.lap,AngleTest.curve,Function.comp_def]

theorem probe_bound (pm : 0 < m) (pg : 0 < γ) (pb : 0 < b) (T z t : ℝ) (x p : Space) :
    ‖probe σ T b z m γ (t,x,p)‖ ≤
      (closedBall (0:Space) (R+1)).indicator
        (fun x => 1 * envelopeAt σ.pa m γ (T-t) b z p (x 1)) x := by
  by_cases h : x ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem h,one_mul,probe,packet,profile,Real.norm_eq_abs]
    have l := variance_pos (spread_pos σ.pa pm pg) pb (T-t) p
    have q : |Spatial.clock t| ≤ 1 := by
      rw [abs_of_nonneg Spatial.clock.nonneg]
      exact Spatial.clock.le_one
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (bell_pos l _)]
    have u := mul_nonneg (abs_nonneg (σ.W p)) (bell_pos l (shift (normal m) (T-t) (x 1-z) p)).le
    apply le_trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) u) q)
    apply le_trans (mul_le_of_le_one_left u (σ.lx x))
    exact (mul_le_of_le_one_left (bell_pos l _).le (σ.lp p)).trans (bell_envelope l _)
  rw [probe_off σ _ _ _ _ _ _ _ h,norm_zero,indicator_of_notMem h]


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
