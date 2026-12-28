/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffParity
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDual
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-! # Stationary magnetic fields and the Maxwell generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate
open Kirchhoff Metric

namespace Obstruction

variable {u v w : State} {T : ℝ} {g : ℝ → State}

theorem pair_ac (c : Integrable g) (d : Graph v w) :
    AbsolutelyContinuousOnInterval (fun t => inner ℂ (forced u g t) v) 0 T := by
  have a : AbsolutelyContinuousOnInterval (interaction u g) 0 T :=
    primitive_ac (back_int c.intervalIntegrable) u
  have b : ContDiff ℝ 1 (fun s => free s v) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun r => (d.derivative r).differentiableAt,
      (free_cont w).congr fun r => (d.derivative r).deriv.symm⟩
  have e : AbsolutelyContinuousOnInterval (fun t => free (-t) v) 0 T :=
    (b.comp contDiff_id.neg).contDiffOn.absolutelyContinuousOnInterval
  simp_rw [forced,pairing]
  exact (a.prodMk e).comp_of_contDiffAt (φ := fun z : State × State => inner ℂ z.1 z.2)
    fun _ _ => (contDiff_fst.inner ℂ contDiff_snd).contDiffAt

def drift (u : State) (g : ℝ → State) (T : ℝ) :=
  (forced u g T - ∫ s in (0:ℝ)..T, g s) - u

theorem pair_drift (c : Integrable g) (d : Graph v w) {k : ℂ}
    (f : ∀ t ∈ Icc 0 T, inner ℂ (forced u g t) w = k) (p : 0 < T) :
    inner ℂ (drift u g T) v = T • (-k) := by
  let A (t : ℝ) := (∫ s in (0:ℝ)..t, g s)
  let F (t : ℝ) := inner ℂ (forced u g t) v - inner ℂ (A t) v
  have a : AbsolutelyContinuousOnInterval A 0 T := by
    simpa only [zero_add] using primitive_ac (t:=T) c.intervalIntegrable (0:State)
  have b : AbsolutelyContinuousOnInterval F 0 T :=
    (pair_ac c d).sub (a.comp_of_contDiffAt (φ := fun z => inner ℂ z v)
      fun _ _ => (contDiff_id.inner ℂ contDiff_const).contDiffAt)
  have h (L : ℂ →L[ℝ] ℝ) : L (inner ℂ (drift u g T) v) = L (T • (-k)) := by
    have m := (b.comp_of_contDiffAt (φ := L) fun _ _ => L.contDiff.contDiffAt).integral_deriv_eq_sub
    have q : (∫ s in (0:ℝ)..T, deriv (L ∘ F) s) = ∫ _ in (0:ℝ)..T, L (-k) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [weak_int u (t:=T) c.intervalIntegrable,
        (show IntervalIntegrable g volume 0 T from c.intervalIntegrable).ae_hasDerivAt_integral]
        with s i j hs
      have t := uIoc_subset_uIcc hs
      have e : HasDerivAt A (g s) s := j t 0 left_mem_uIcc
      have l : HasDerivAt F (-k) s := by
        have r := (i t v w d).sub (e.inner ℂ (hasDerivAt_const s v))
        rw [inner_zero_right,zero_add,f s (by rwa [uIcc_of_le p.le] at t),
          sub_right_comm,sub_self,zero_sub] at r
        exact r
      exact (L.hasFDerivAt.comp_hasDerivAt s l).deriv
    rw [q,intervalIntegral.integral_const,sub_zero] at m
    rw [map_smul]
    simpa [Function.comp_apply,F,A,initial,drift,inner_sub_left] using m.symm
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)


theorem electric_part (d : Graph v w) : Graph (v + reverse v) (w - reverse w) := by
  unfold Graph
  rw [map_add,map_sub,transform_reverse,transform_reverse]
  filter_upwards [d,Lp.coeFn_add (fourier v) (reverse (fourier v)),
    Lp.coeFn_sub (fourier w) (reverse (fourier w)),reverse_ae (fourier v),
    reverse_ae (fourier w)] with ξ e f h a b
  rw [f,h,Pi.sub_apply,Pi.add_apply,a,b,e,flipSymbol,sub_neg_eq_add,map_add]

/-- If the magnetic part of a forced Maxwell orbit is fixed on a positive
interval, the magnetic initial data already have square-integrable curl.
The electric field is free to evolve. -/
theorem fixed_graph (c : Integrable g) (p : 0 < T)
    (f : ∀ s ∈ Icc (0:ℝ) T, forced u g s - reverse (forced u g s) = u + u) :
    ∃ V, Graph u V := by
  let R := drift u g T
  refine ⟨((2*(T:ℂ))⁻¹) • (R + reverse R),graph_of_tests ?_⟩
  intro φ
  let A := φ.toLp 2 volume
  let B := (curls φ).toLp 2 volume
  have e : ∀ t ∈ Icc 0 T, inner ℂ (forced u g t) (B - reverse B) = inner ℂ (u+u) B := by
    intro t ht
    rw [inner_sub_right,← reverse_pair,← inner_sub_left,f t ht]
  have z : inner ℂ R (A+reverse A) = T • (-inner ℂ (u+u) B) :=
    pair_drift c (electric_part (schwartz_graph φ)) e p
  rw [inner_add_right,← reverse_pair,← inner_add_left,inner_add_left u u] at z
  change inner ℂ A _ + inner ℂ B u = 0
  rw [← inner_conj_symm,← inner_conj_symm B u,← map_add,
    map_eq_zero_iff _ (starRingEnd ℂ).injective,
    inner_smul_left,z,Complex.real_smul]
  have h : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  simp only [map_inv₀,map_mul,map_ofNat,Complex.conj_ofReal]
  field_simp
  ring

end Obstruction
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
