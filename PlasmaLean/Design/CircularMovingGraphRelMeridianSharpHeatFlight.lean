/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatAngular

/-! # Streaming and force derivatives along the transported coordinates -/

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


open Bath

variable {W D V ψ : Space → ℝ} {T : ℝ} {p q X Y : Space}

/-- A kinetic test before adding a time cutoff. -/
def packet (ψ W D V : Space → ℝ) (T b z : ℝ) (a : ℝ × Point) :=
  ψ a.2.1 * profile W D V (T-a.1) b (a.2.1 1-z) a.2.2

theorem packet_smooth (c : ContDiff ℝ ∞ ψ) (w : ContDiff ℝ ∞ W)
    (d : ContDiff ℝ ∞ D) (v : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < D p)
    (pb : 0 < b) (T z : ℝ) :
    ContDiff ℝ 2 (packet ψ W D V T b z) := by
  have h : ContDiff ℝ 2 (fun a : ℝ × Point => (T-a.1,a.2.1 1-z,a.2.2)) := by fun_prop
  exact ((c.of_le (by simp)).comp contDiff_snd.fst).mul
    ((profile_smooth w d v pos pb).comp h)

def drift (ψ W D V : Space → ℝ) (X p Y q : Space) : Fin 5 → ℝ :=
  ![fderiv ℝ ψ X Y * W p + ψ X * fderiv ℝ W p q,
    ψ X * W p * fderiv ℝ V p q, ψ X * W p * fderiv ℝ D p q, 0, 0]

theorem drift_continuous (c : ContDiff ℝ ∞ ψ) (w : ContDiff ℝ ∞ W)
    (d : ContDiff ℝ ∞ D) (v : ContDiff ℝ ∞ V) (j : Fin 5) :
    Continuous (fun a : (Space × Space) × (Space × Space) =>
      drift ψ W D V a.1.1 a.1.2 a.2.1 a.2.2 j) := by
  have s := c.continuous
  have t := w.continuous
  have c₁ := c.continuous_fderiv (by simp)
  have w₁ := w.continuous_fderiv (by simp)
  have d₁ := d.continuous_fderiv (by simp)
  have v₁ := v.continuous_fderiv (by simp)
  fin_cases j <;> simp [drift] <;> fun_prop

private theorem straight {F : Space → ℝ} (f : ContDiff ℝ ∞ F) (p q : Space) :
    HasDerivAt (fun r : ℝ => F (p+r•q)) (fderiv ℝ F p q) 0 := by
  have k : HasDerivAt (fun r : ℝ => p+r•q) q 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  simpa only [zero_smul,add_zero,Function.comp_def] using
    ((f.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 k)

private theorem along_shift (v : ContDiff ℝ ∞ V) (e : Y 1 = V p)
    (t T z : ℝ) (X q : Space) :
    HasDerivAt (fun r : ℝ => shift V (T-(t+r)) ((X+r•Y) 1-z) (p+r•q))
      ((T-t) * fderiv ℝ V p q) 0 := by
  have k : HasDerivAt (fun r : ℝ => (X+r•Y) 1-z) (Y 1) 0 := by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (Y 1)).const_add (X 1)).sub_const z)
  have j := k.fun_add ((((hasDerivAt_id' (0:ℝ)).const_add t).const_sub T).fun_mul (straight v p q))
  unfold shift
  convert j using 1
  simp [e]

private theorem along_variance (d : ContDiff ℝ ∞ D) (h : t ≤ T) (b : ℝ) (p q : Space) :
    HasDerivAt (fun r : ℝ => variance D (T-(t+r)) b (p+r•q))
      ((T-t)^3 * fderiv ℝ D p q - 3*(T-t)^2*D p) 0 := by
  have j := ((cubic_deriv _).comp 0 (((hasDerivAt_id' (0:ℝ)).const_add t).const_sub T))
  have k := (j.fun_mul (straight d p q)).const_add (b^2)
  unfold variance
  convert k using 1
  · rfl
  simp only [Function.comp_apply,add_zero,zero_smul,cubic_eq (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

theorem packet_deriv (c : ContDiff ℝ ∞ ψ) (w : ContDiff ℝ ∞ W)
    (d : ContDiff ℝ ∞ D) (v : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < D p)
    (pb : 0 < b) (h : t ≤ T) (e : Y 1 = V p) (X q : Space) (z : ℝ) :
    fderiv ℝ (packet ψ W D V T b z) (t,X,p) (1,Y,q) =
      residual (drift ψ W D V X p Y q) (T-t) (variance D (T-t) b p)
        (shift V (T-t) (X 1-z) p) -
      ψ X * W p * 3 * D p * (T-t)^2 * second (variance D (T-t) b p)
        (shift V (T-t) (X 1-z) p) := by
  have a := along_variance d h b p q
  have k : 0 < variance D (T-(t+0)) b (p+(0:ℝ)•q) := variance_pos pos pb _ _
  have g := (straight c X Y).fun_mul
    (gradient_path (straight w p q) a (along_shift v e t T z X q) k)
  have l : HasDerivAt (fun r : ℝ => (t+r,X+r•Y,p+r•q)) (1,Y,q) 0 := by
    have j (a b : Space) : HasDerivAt (fun r : ℝ => a+r•b) b 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
    exact ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk ((j X Y).prodMk (j p q))
  have m := ((packet_smooth c w d v pos pb T z).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 l
  have n := m.unique g
  simp only [add_zero,zero_smul] at n
  rw [n]
  simp [residual,drift,gradient]
  ring

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
