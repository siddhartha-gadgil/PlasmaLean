/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxAngular

/-! # A compact kinetic test for absolute meridional flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open Bath

variable {angle : Fin 6 → ℝ → ℝ} {δ : ℝ} {c : Space}
    {i : Fin 6} {D H : Flight.Field}

def probe (pr : 0 < R) (z b h L e a : ℝ) : Weight :=
  fun i => Spatial.select (L+1) i (strip pr z b h) (gate e a i) i

variable (pr : 0 < R)

theorem probe_regular :
    Test (probe pr z b h L e a) ∧ ∀ i, ContDiff ℝ 1 (probe pr z b h L e a i) := by
  have k (i : Fin 6) := Spatial.select_test (L+1) i
    (strip_smooth pr (z:=z) (b:=b) (h:=h)) (strip_compact pr) (gate_smooth e a i)
  exact ⟨⟨fun i => (k i).1.cont i,fun i => (k i).1.supp i⟩,fun i =>
    ((k i).2 i).of_le (by norm_num)⟩

theorem probe_bound (L e a t : ℝ) (c x : Space) (i : Fin 6) (p : Space) :
    ‖eval (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,i,p)‖ ≤
      primitiveCap * ‖charges e‖ := by
  simp only [eval,Sample.offsetTest,probe,Spatial.select,ite_true,add_sub_cancel_right,norm_mul]
  have q {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
      (g : ContDiffBump (0:E)) (w : E) : ‖g w‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg g.nonneg]
    exact g.le_one
  exact mul_le_mul
    ((mul_le_of_le_one_left (norm_nonneg _) (q _ _)).trans (strip_norm pr _))
    ((mul_le_of_le_one_left (norm_nonneg _) (q _ _)).trans (gate_norm _ _ _ _))
    (by positivity) primitiveCap_pos

theorem probe_off (pb : 0 < b) (bh : b ≤ h) (L e a t : ℝ) (c x : Space) (i : Fin 6) (p : Space)
    (hx : x ∉ patch (R+1) z (2*h)) :
    eval (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,i,p) = 0 := by
  simp [eval,Sample.offsetTest,probe,Spatial.select,strip_off pr pb bh hx]

theorem probe_far (pl : 0 < L) (e a t : ℝ) (c x : Space) (i : Fin 6) (p : Space)
    (hp : p ∉ closedBall 0 (L+3)) :
    eval (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,i,p) = 0 := by
  have d : (Spatial.bump (L+1)).rOut ≤ dist p 0 := by
    change |L+1|+2 ≤ _
    rw [abs_of_pos (by linarith : 0 < L+1)]
    linarith [lt_of_not_ge (fun h => hp (mem_closedBall.mpr h))]
  simp [eval,Sample.offsetTest,probe,Spatial.select,(Spatial.bump (L+1)).zero_of_le_dist d]

theorem probe_local (ht : t ∈ Icc (0:ℝ) 10) (hp : p ∈ closedBall 0 L) :
    eval (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,i,p) =
      strip pr z b h x * gate e a i p := by
  simp only [eval,Sample.offsetTest,probe,add_sub_cancel_right]
  exact (Spatial.select_local ht x (closedBall_subset_ball (lt_add_one _) hp)).eq_of_nhds

theorem probe_jump (ht : t ∈ Icc (0:ℝ) 10) (hp : p ∈ closedBall 0 L) :
    eval (jumpWeight angle δ (Sample.offsetTest c (probe pr z b h L e a))) t (x+c,i,p) =
      strip pr z b h x * AngleTest.operator (gate e a i) p (angle i ‖p‖) δ := by
  let φ := Sample.offsetTest c (probe pr z b h L e a)
  have j (q) (v : ‖q‖ = ‖p‖) : φ i (t,x+c,q) = strip pr z b h x * gate e a i q :=
    probe_local pr ht (mem_closedBall_zero_iff.mpr (v.le.trans (mem_closedBall_zero_iff.mp hp)))
  rw [eval,jumpWeight]
  change AngleTest.operator (fun q => φ i (t,x+c,q)) p (angle i ‖p‖) δ = _
  simp only [AngleTest.operator,j _ (turn_same _ _ _),j p rfl,← Finset.mul_sum]
  ring

def kick (e : ℝ) (i : Fin 6) (p E B : Space) :=
  charges e i • (E + cross (V (masses i) p) B)

theorem kick_bound (e : ℝ) (i : Fin 6) (p E B : Space) :
    ‖kick e i p E B‖ ≤ ‖charges e‖ * (‖E‖ + ‖B‖) := by
  rw [kick,norm_smul]
  refine mul_le_mul (norm_le_pi_norm _ _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)
  exact add_le_add le_rfl ((norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (V_bound (masses_pos i) p)))

theorem probe_stream (ht : t ∈ Icc (0:ℝ) 10) (hp : p ∈ closedBall 0 L) :
    eval (stream masses (charges e) D H (Sample.offsetTest c (probe pr z b h L e a))) t (x+c,i,p) =
      strip pr z b h x * fderiv ℝ (gate e a i) p (kick e i p (D.val t (x+c)) (H.val t (x+c))) +
      gate e a i p * fderiv ℝ (strip pr z b h) x (V (masses i) p) := by
  let xx := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have dx := ((strip_smooth pr (z:=z) (b:=b) (h:=h)).differentiable (by simp) x).hasFDerivAt.comp
    (t,x,p) xx.hasFDerivAt
  have dp := ((gate_smooth e a i).differentiable (by simp) p).hasFDerivAt.comp (t,x,p) pp.hasFDerivAt
  have f : fderiv ℝ (fun y : ℝ × Point => strip pr z b h y.2.1 * gate e a i y.2.2) (t,x,p) =
      _ := (dx.mul dp).fderiv
  rw [eval,stream,Transport.translate_deriv (probe_regular pr).2,probe,
    (Spatial.select_local ht x (closedBall_subset_ball (lt_add_one _) hp)).fderiv_eq,f]
  rfl

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
