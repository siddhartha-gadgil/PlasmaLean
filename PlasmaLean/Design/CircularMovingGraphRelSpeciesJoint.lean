/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesLimit
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport

/-! # Volume-preserving relativistic transport with a species coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal


theorem perturbation_limit {ι : Type} {l : Filter ι} {a b : ι → ℝ} {t : ℝ}
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 0)) (K : ℝ) :
    Tendsto (fun n => gronwallBound 0 (a n * K) (a n * b n) 1) l (𝓝 0) := by
  by_cases k : K = 0
  · simpa [k,gronwallBound] using ha.mul hb
  have e (x y : ℝ) : gronwallBound 0 (x * K) (x*y) 1 = y/K*(Real.exp (x*K) - 1) := by
    by_cases h : x = 0
    · simp [h,gronwallBound]
    simp only [gronwallBound,mul_ne_zero h k,ite_false,zero_mul,zero_add,mul_one]
    rw [mul_div_mul_left _ _ h]
  simp_rw [e]
  simpa using (hb.div_const K).mul ((Real.continuous_exp.continuousAt.tendsto.comp (ha.mul_const K)).sub_const 1)

variable {ι : Type} {l : Filter ι} {D H : ι → Field} {δ S T : ι → ℝ} {s t : ℝ}

def segment (m q : ℝ) (pm : 0 < m) (E B : Field) (s t : ℝ) : C(Point,Point) :=
  ⟨(lorentz q E B pm).run s t,((lorentz q E B pm).differentiable _ _).continuous⟩

theorem segment_limit (m q : ℝ) (pm : 0 < m) (E B : Field)
    (hs : Tendsto S l (𝓝 s)) (ht : Tendsto T l (𝓝 t)) (lim : Tendsto δ l (𝓝 0))
    (close : ∀ᶠ n in l, ∀ u ∈ uIcc (S n) (T n), ∀ x,
      dist ((D n).val u x) (E.val u x) + dist ((H n).val u x) (B.val u x) ≤ δ n) :
    Tendsto (fun n => segment m q pm (D n) (H n) (S n) (T n)) l
      (𝓝 (segment m q pm E B s t)) := by
  have c : Continuous (fun w : ℝ × ℝ => segment m q pm E B w.1 w.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((lorentz q E B pm).smooth.continuous.comp
        (show Continuous (fun z : (ℝ × ℝ) × Point => (z.1.1,z.2,z.1.2)) by fun_prop))
  have u := c.continuousAt.tendsto.comp (hs.prodMk_nhds ht)
  have b := perturbation_limit (ht.sub hs).abs
    (show Tendsto (fun n => |q| * δ n) l (𝓝 0) by simpa using lim.const_mul |q|)
    (lorentz q E B pm).K
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun A hA =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have j := Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp u A hA) _ (half_pos hε)
  filter_upwards [j,close,b.eventually (gt_mem_nhds (half_pos hε))] with n r a w x hx
  refine lt_of_le_of_lt (dist_triangle _ (segment m q pm E B (S n) (T n) x) _) ?_
  rw [← add_halves ε]
  refine add_lt_add (r x hx) ?_
  rw [dist_comm]
  exact (stability q E B pm _ _ a x).trans_lt w

/-- Strong joint continuity with both flight times, data and fields varying.
Field comparison is required only on the actual time interval used in each flight. -/
theorem joint_limit (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (E B : Field)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hs : Tendsto S l (𝓝 s)) (ht : Tendsto T l (𝓝 t)) (lim : Tendsto δ l (𝓝 0))
    (close : ∀ᶠ n in l, ∀ u ∈ uIcc (S n) (T n), ∀ x,
      dist ((D n).val u x) (E.val u x) + dist ((H n).val u x) (B.val u x) ≤ δ n)
    {f : ι → Lp ℝ p ν} {f₀ : Lp ℝ p ν} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun n => transport m q pm (D n) (H n) p (S n) (T n) (f n))
      l (𝓝 (transport m q pm E B p s t f₀)) := by
  let hreg := regular
  let g (a b : Field) (r u : ℝ) (i : Fin 6) := segment (m i) (q i) (pm i) a b r u
  have c : Tendsto (fun n => g (D n) (H n) (T n) (S n)) l (𝓝 (g E B t s)) :=
    tendsto_pi_nhds.mpr fun i =>
      segment_limit (m i) (q i) (pm i) E B ht hs lim (D := D) (H := H)
        (close.mono fun n h => by rwa [uIcc_comm])
  let G (w : Fin 6 → C(Point,Point)) : C(Phase,Phase) :=
    ⟨combine w, combine_cont.comp (continuous_const.prodMk continuous_id)⟩
  have cG := ContinuousMap.continuous_of_continuous_uncurry G combine_cont
  exact hf.compMeasurePreservingLp (cG.continuousAt.tendsto.comp c)
    (fun n => preserves m q pm (D n) (H n) (T n) (S n)) (preserves m q pm E B t s) hp
