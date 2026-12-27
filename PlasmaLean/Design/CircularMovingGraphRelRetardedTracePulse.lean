/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceInputs

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

open Spatial

/-- Absolute phase discrepancies satisfy the spatial test inequality. -/
theorem kato_localized (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {w : Fin 6 → Space → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) (pw : ∀ i p, 0 ≤ w i p)
    (rw : ∀ i x y, ‖x‖ = ‖y‖ → w i x = w i y) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => absolute (f v - d v)
    let Z := fun v => absolute (residual a h δ f d l v)
    Localized m q (E k p u) (B k p D u) Y Z T w ∧
      ∀ t, ∀ᵐ z ∂ν, Y t z = |f t z - eval χ t z| := by
  intro d l Y Z
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy : Continuous Y := absolute_cont.comp (r.evolution.equation.cont.sub cd)
  have cz : Continuous Z := absolute_cont.comp (r.residual_cont cd cl)
  refine ⟨⟨p,cy,cz,hw,kw,?_⟩,?_⟩
  · intro ψ cψ kψ pos
    exact r.kato pd c s (tensor_cont cψ hw) (tensor_compact kψ kw)
      (fun _ ht _ => mul_nonneg (pos _ _ ⟨ht.1.le,ht.2.le⟩) (pw _ _))
      (fun _ _ i _ x y e => congrArg (_ * ·) (rw i x y e))
  intro t
  have e : Test χ := ⟨fun i => (c i).continuous,s⟩
  filter_upwards [e.density_ae t,Lp.coeFn_sub (f t) (d t),absolute_ae (f t - d t)]
    with z h1 h2 h3
  change d t z = _ at h1
  exact h3.trans (by rw [h2,Pi.sub_apply,h1])

theorem scaled_moment (d : ℝ) (t : ℝ) (y : Total) :
    moment φ t (d • y) = d * moment φ t y := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul d y] with z hz
  rw [hz,Pi.smul_apply,smul_eq_mul]
  ring

/-- Squared phase discrepancies satisfy the same inequality with a scaled cost. -/
theorem square_localized (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {w : Fin 6 → Space → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) (pw : ∀ i p, 0 ≤ w i p)
    (rw : ∀ i x y, ‖x‖ = ‖y‖ → w i x = w i y)
    (A : ℝ≥0) (bd : ∀ t ∈ Icc 0 T, ∀ z, M+t*N + |eval χ t z| ≤ A) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => (Entropy.quadratic A).lift (f v - d v)
    let Z := fun v => (2 * (A:ℝ)) • absolute (residual a h δ f d l v)
    Localized m q (E k p u) (B k p D u) Y Z T w ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, Y t z = (f t z - eval χ t z)^2 := by
  intro d l Y Z
  let b := Entropy.quadratic A
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy : Continuous Y := (b.lip.continuous_compLp b.zero).comp
    (r.evolution.equation.cont.sub cd)
  have cz : Continuous Z := (absolute_cont.comp (r.residual_cont cd cl)).const_smul (2*(A:ℝ))
  refine ⟨⟨p,cy,cz,hw,kw,?_⟩,?_⟩
  · intro ψ cψ kψ pos
    have j := tensor_cont cψ hw
    have aψ := tensor_compact kψ kw
    have x : Test (tensor ψ w) := ⟨fun i => (j i).continuous,aψ⟩
    have y := stream_test m q (E k p u) (B k p D u) j aψ pm
    rw [add_assoc,← intervalIntegral.integral_add ((x.continuous_moment cz).intervalIntegrable ..)
      ((y.continuous_moment cy).intervalIntegrable ..)]
    simp only [Z,scaled_moment]
    exact r.deviation_balance b pd c s j aψ
      (fun _ ht _ => mul_nonneg (pos _ _ ⟨ht.1.le,ht.2.le⟩) (pw _ _))
      (fun _ _ i _ x y e => congrArg (_ * ·) (rw i x y e))
  intro t ht
  have e : Test χ := ⟨fun i => (c i).continuous,s⟩
  filter_upwards [r.evolution.box t ht,e.density_ae t,Lp.coeFn_sub (f t) (d t),
    b.lift_ae (f t - d t)] with z h1 h2 h3 h4
  change d t z = _ at h2
  change b.lift (f t - d t) z = _
  rw [h4,h3,Pi.sub_apply,h2]
  apply Entropy.quadratic_val
  refine (abs_sub _ _).trans ((add_le_add ?_ le_rfl).trans (bd t ht z))
  rw [abs_of_nonneg h1.1]
  exact h1.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
