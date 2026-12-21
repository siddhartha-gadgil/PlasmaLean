/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTube
public import PlasmaLean.Design.CircularPersistSmall

/-! # Small launches remain in the original moving tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {ι : Type*} {l : Filter ι} {T : ℝ}
  {F : ι → ℝ → Plane → Plane} {A : ℝ → Plane →L[ℝ] Plane}

def Tracks (X : Plane → ℝ → Plane) (F : ℝ → Plane → Plane) (z : Plane) (T ε : ℝ) :=
  X z 0 = z ∧ ∀ t ∈ Icc (-T) T, HasDerivAt (X z) (F t (X z t)) t ∧ ‖X z t‖ < ε

theorem LocalBounds.exists_clamped {f : ℝ → Plane → Plane} {r K : ℝ}
    (b : LocalBounds f T r K) (pt : 0 ≤ T) (pr : 0 < r) (pk : 0 < K) :
    ∃ X : Plane → ℝ → Plane, ∀ z ∈ closedBall (0:Plane) 1, X z 0 = z ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (X z) (f t (TubeFlow.clamp r (X z t))) t := by
  apply small_family pt pr pk.le _ b.2 (fun t ht => (b.1 t ht 0 (mem_closedBall_self pr.le)).2)
  intro x hx t ht
  exact ((b.1 t ht x hx).1.continuousAt.comp
    (f := fun s : ℝ => (s,x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

theorem NearZero.track (h : NearZero F l T A) (pt : 0 ≤ T) :
    ∃ X : ι → Plane → ℝ → Plane, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, ∀ z : Plane, ‖z‖ < δ → Tracks (X i) (F i) z T ε := by
  obtain ⟨r,K,pr,pk,b⟩ := h.bounds
  choose! X path using fun i hi => LocalBounds.exists_clamped
    (f := F i) (T := T) (r := r) (K := K) hi pt pr pk
  refine ⟨X,?_⟩
  intro ε pe
  have tiny : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gronwallBound 0 K (K*δ+δ) T + δ < min ε r := by
    have c : Continuous (fun d : ℝ => gronwallBound 0 K (K*d+d) T + d) :=
      ((gronwallBound_continuous_ε 0 K T).comp (by fun_prop : Continuous (fun d => K*d+d))).add
        continuous_id
    exact c.continuousWithinAt.tendsto.eventually (gt_mem_nhds
      (by simp [gronwallBound_ε0,pe,pr] : gronwallBound 0 K (K*0+0) T + 0 < min ε r))
  obtain ⟨δ,sm,pδ,cap⟩ := (tiny.and (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).exists
  obtain ⟨s,ps,small⟩ := h.close δ pδ
  refine ⟨δ,pδ,?_⟩
  filter_upwards [b,small] with i bi hi z hz
  obtain ⟨init,sol⟩ := path i bi z (by simpa using (hz.trans cap).le)
  let f := fun t => F i t (TubeFlow.clamp r (X i z t))
  have rate (t) (ht : t ∈ Icc (-T) T) : ‖f t‖ ≤ K*‖X i z t - z‖ + (K*δ+δ) := by
    have c : ‖TubeFlow.clamp r (X i z t)‖ ≤ ‖X i z t‖ := by
      rcases le_total ‖X i z t‖ r with lt|lt
      · rw [TubeFlow.clamp_eq pr lt]
      exact le_trans (by simpa using TubeFlow.clamp_mem pr (X i z t) :
        ‖TubeFlow.clamp r (X i z t)‖ ≤ r) lt
    have a := bi.2 t ht _ (TubeFlow.clamp_mem pr (X i z t)) _ (mem_closedBall_self pr.le)
    rw [sub_zero] at a
    have e := (hi t ht 0 (mem_closedBall_self ps.le)).2.1
    change ‖f t - F i t 0‖ ≤ _ at a
    have k : ‖TubeFlow.clamp r (X i z t)‖ ≤ ‖X i z t - z‖ + δ :=
      c.trans ((norm_le_norm_sub_add _ z).trans (by linarith))
    linarith [mul_le_mul_of_nonneg_left k pk.le, norm_le_norm_sub_add (f t) (F i t 0)]
  refine ⟨init,?_⟩
  intro t ht
  have h0 : X i z 0 - z = 0 := sub_eq_zero.mpr init
  have est := FlowVariation.two_sided (f := fun s => X i z s - z) (df := f)
    pk.le (by positivity : 0 ≤ K*δ+δ) (fun s hs => (sol s hs).sub_const _) h0 rate t ht
  have close := (norm_le_norm_sub_add (X i z t) z).trans_lt
    ((add_lt_add_of_le_of_lt est hz).trans sm)
  obtain ⟨a,d⟩ := lt_min_iff.mp close
  exact ⟨by simpa only [TubeFlow.clamp_eq pr d.le] using sol t ht,a⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
