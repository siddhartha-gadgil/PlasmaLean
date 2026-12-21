/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSmoothSpeed
public import PlasmaLean.Design.CircularNormalForm
public import PlasmaLean.Theory.Circular.SmoothEndpoint

/-! # Finite-order smoothness of the section map and its cubic error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

theorem return_smooth (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) (n : ℕ) :
    ContDiffAt ℝ n g.returnMap 0 := by
  apply FlowVariation.smooth_endpoint n (X := g.u) (T := 2*π) (F := speed p)
    (by positivity) (fun t _ => speed_smooth hh hp t) _ (g.small hh hp)
  filter_upwards [g.solution] with z hz
  exact ⟨hz.1,fun t ht => (hz.2 t ht).1⟩

def cubicError (g : Flow p (2*π)) (e : OpenPartialHomeomorph Plane Plane)
    (A B τ : ℝ) (x : Plane) :=
  e (g.returnMap (e.symm x)) - monodromy x - (τ * energy A B x) • tangentMap A B (monodromy x)

theorem MagneticTwist.smooth_error {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      (∀ n : ℕ, ContDiffAt ℝ n (g.cubicError e A B τ) 0) ∧
      g.cubicError e A B τ =o[𝓝 (0:Plane)] (fun x => ‖x‖^3) := by
  obtain ⟨e,src,h0,ce,d,ae,r⟩ := h.normal_form hh hp hA hB ha hb hd
  refine ⟨e,src,h0,ce,d,ae,?_,r⟩
  intro n
  have tgt : (0:Plane) ∈ e.target := h0 ▸ e.map_source src
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have ci : ContDiffAt ℝ n (e.symm : Plane → Plane) 0 :=
    e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ Plane) tgt
      (by rw [iz]; exact d.hasFDerivAt) (ce n).contDiffAt
  have cr : ContDiffAt ℝ n g.returnMap (e.symm 0) := by rw [iz]; exact g.return_smooth hh hp n
  have ct : ContDiffAt ℝ n (fun z => e (g.returnMap (e.symm z))) 0 :=
    (ce n).contDiffAt.comp _ (cr.comp _ ci)
  have cm : ContDiff ℝ n monodromy := by unfold monodromy X Y Rotation.u Rotation.v; fun_prop
  apply (ct.sub cm.contDiffAt).sub
  unfold tangentMap energy ellipseDot
  fun_prop

theorem rescale_limit {f : Plane → Plane}
    (h : f =o[𝓝 (0:Plane)] (fun x => ‖x‖^3)) (z : Plane) :
    Tendsto (fun t : ℝ => (t^3)⁻¹ • f (t • z)) (𝓝[≠] 0) (𝓝 0) := by
  have ct : Tendsto (fun t : ℝ => t • z) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • z) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let b := δ / (‖z‖^3+1)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [ct.eventually ((Asymptotics.isLittleO_iff.mp h) hb),self_mem_nhdsWithin]
    with t ht hn
  change t ≠ 0 at hn
  rw [dist_zero_right,norm_smul,norm_inv,norm_pow]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖t • z‖^3),norm_smul,mul_pow] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt
  have hz : b * (‖z‖^3+1) = δ := div_mul_cancel₀ _ (by positivity)
  rw [mul_left_comm b,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 (norm_ne_zero_iff.mpr hn)),one_mul]
  linarith

end PlasmaLean.Circular.Construction.Flow
