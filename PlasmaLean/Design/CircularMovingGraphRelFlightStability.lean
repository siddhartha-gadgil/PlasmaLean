/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTest
public import PlasmaLean.Design.CircularMovingGraphRelFlightBounds
public import PlasmaLean.Design.CircularMovingGraphRelFlightLp
import Mathlib.Analysis.InnerProductSpace.Trace


/-! # Relativistic Lorentz driver -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open Fields Collision Average
open scoped RealInnerProductSpace
open Filter Topology
open scoped ENNReal NNReal

variable {m : ℝ} (q : ℝ) (E B : Field) (hm : 0 < m)

include hm in
theorem force_change (E' B' : Field) (t : ℝ) (x : Point) :
    dist (force m q E' B' t x) (force m q E B t x) ≤ |q| *
      (dist (E'.val t x.1) (E.val t x.1) + dist (B'.val t x.1) (B.val t x.1)) := by
  simp only [dist_eq_norm,force,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    sub_self,norm_zero,← smul_sub,norm_smul,Real.norm_eq_abs]
  refine max_le (by positivity) ?_
  rw [add_sub_add_comm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add le_rfl ?_))
    (abs_nonneg _)
  change ‖crossBilinear _ _ - crossBilinear _ _‖ ≤ _
  rw [← map_sub]
  exact (norm_cross_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (V_bound hm _))

/-- A common estimate both for forward flight and inverse transport. Only the
unperturbed Lipschitz constant enters; small perturbations need no derivative estimate. -/
theorem stability (E' B' : Field) {s t δ : ℝ}
    (close : ∀ u ∈ uIcc s t, ∀ x,
      dist (E'.val u x) (E.val u x) + dist (B'.val u x) (B.val u x) ≤ δ) (x : Point) :
    dist ((lorentz q E' B' hm).run s t x) ((lorentz q E B hm).run s t x) ≤
      gronwallBound 0 (|t-s| * (lorentz q E B hm).K) (|t-s| * (|q| * δ)) 1 := by
  let d := lorentz q E B hm
  let a := lorentz q E' B' hm
  let T := fun r => s + r*(t-s)
  let F := fun (b : Driver Point) (r : ℝ) => b.run s (T r) x
  let G := fun (b : Driver Point) (r : ℝ) (y : Point) => (t-s) • b.v (T r) y
  have ode (b : Driver Point) (r : ℝ) : HasDerivAt (F b) (G b r (F b r)) r :=
    (b.ode s (T r) x).scomp r (by
      simpa [T] using ((hasDerivAt_id' r).mul_const (t-s)).const_add s)
  have c (b : Driver Point) : Continuous (F b) :=
    continuous_iff_continuousAt.mpr (fun r => (ode b r).continuousAt)
  have l (r : ℝ) : LipschitzWith (‖t-s‖₊ * d.K) (G d r) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    simp only [G,dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnNorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((d.lip (T r)).norm_sub_le y z) (norm_nonneg _)
  have b (r : ℝ) (h : r ∈ Ico (0:ℝ) 1) :
      dist (G a r (F a r)) (G d r (F a r)) ≤ |t-s| * (|q| * δ) := by
    have j : T r ∈ uIcc s t := by
      rw [mem_uIcc]
      unfold T
      rcases le_total s t with u|u
      · left; constructor <;> nlinarith [h.1,h.2]
      · right; constructor <;> nlinarith [h.1,h.2]
    unfold G
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((force_change q E B hm E' B' (T r) (F a r)).trans
      (mul_le_mul_of_nonneg_left (close _ j _) (abs_nonneg _))) (abs_nonneg _)
  have u := dist_le_of_approx_trajectories_ODE l (c a).continuousOn
    (fun r _ => (ode a r).hasDerivWithinAt) b (c d).continuousOn
    (fun r _ => (ode d r).hasDerivWithinAt) (εg := 0) (fun _ _ => by simp)
    (δ := 0) (by simp [F,T]) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [F,T,d,a] using u

variable {ι : Type} {l : Filter ι} {D H : ι → Field} {δ : ι → ℝ} {s t : ℝ}

/-- Uniform convergence of flights from uniform field convergence on the time slab. -/
theorem run_limit (lim : Tendsto δ l (𝓝 0))
    (close : ∀ᶠ n in l, ∀ u ∈ uIcc s t, ∀ x,
      dist ((D n).val u x) (E.val u x) + dist ((H n).val u x) (B.val u x) ≤ δ n) :
    TendstoUniformly (fun n => (lorentz q (D n) (H n) hm).run s t)
      ((lorentz q E B hm).run s t) l := by
  have b : Tendsto (fun n =>
      gronwallBound 0 (|t-s| * (lorentz q E B hm).K) (|t-s| * (|q| * δ n)) 1) l (𝓝 0) := by
    unfold gronwallBound
    split_ifs
    · simpa using ((lim.const_mul |q|).const_mul |t-s|)
    · simpa using (((lim.const_mul |q|).const_mul |t-s|).div_const
        (|t-s| * (lorentz q E B hm).K)).mul_const
          (Real.exp (|t-s| * (lorentz q E B hm).K) - 1)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [close,b.eventually (gt_mem_nhds hε)] with n c h x
  rw [dist_comm]
  exact (stability q E B hm _ _ c x).trans_lt h

/-- Perturbing both the field and initial density gives strong convergence for finite p. -/
theorem transport_limit (μ : Measure Point) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (lim : Tendsto δ l (𝓝 0))
    (close : ∀ᶠ n in l, ∀ u ∈ uIcc s t, ∀ x,
      dist ((D n).val u x) (E.val u x) + dist ((H n).val u x) (B.val u x) ≤ δ n)
    {f : ι → Lp ℝ p μ} {f₀ : Lp ℝ p μ} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun n => (lorentz q (D n) (H n) hm).transportLp μ p s t (f n))
      l (𝓝 ((lorentz q E B hm).transportLp μ p s t f₀)) := by
  let g (a b : Field) : C(Point,Point) :=
    ⟨(lorentz q a b hm).run t s, ((lorentz q a b hm).differentiable _ _).continuous⟩
  rw [uIcc_comm] at close
  have c : Tendsto (fun n => g (D n) (H n)) l (𝓝 (g E B)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
      (run_limit q E B hm lim close).tendstoUniformlyOn
  exact hf.compMeasurePreservingLp c (fun n => (lorentz q (D n) (H n) hm).preserves μ t s)
    ((lorentz q E B hm).preserves μ t s) hp
