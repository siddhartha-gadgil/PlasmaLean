/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceRamp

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

/-- The spatial absolute error supplies the full cone law after any nonnegative initial ramp. -/
theorem kato_cone (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {w : Fin 6 → Space → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) (pw : ∀ i p, 0 ≤ w i p)
    (rw : ∀ i x y, ‖x‖ = ‖y‖ → w i x = w i y)
    {v : ℝ} (sub : ∀ z, mass w z ≠ 0 → ‖speed m z‖ ≤ v)
    {η : ℝ → ℝ} (e : ContDiff ℝ 1 η) (pos : ∀ s, 0 ≤ η s) (zero : η 0 = 0) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun t => absolute (f t - d t)
    let Z := fun t => absolute (residual a h δ f d l t)
    (∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, Y t z = |f t z - eval χ t z|) ∧
    ∃ (U : Base → ℝ) (F : Base → Space) (J : Base → ℝ),
      Measurable F ∧ Measurable J ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y,
        Project m q (E k p u) (B k p D u) w Y Z U F J t y) ∧
      ∀ x, Lateral.Inputs x T v (fun y => U y * η y.2) (fun y => η y.2 • F y)
        0 (fun y => J y * η y.2 + U y * deriv η y.2) := by
  intro d l Y Z
  obtain ⟨law,g⟩ := r.kato_localized pd c s hw kw pw rw
  have b : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, 0 ≤ Y t z :=
    fun t _ => (g t).mono fun z hz => hz.symm ▸ abs_nonneg _
  obtain ⟨U,F,J,mf,mj,a1,a2⟩ := law.inputs pm pw b sub
  exact ⟨fun t _ => g t,U,F,J,mf,mj,a1,fun x => Spatial.ramp (a2 x) e pos zero⟩

/-- The spatial squared error supplies the full cone law after any nonnegative initial ramp. -/
theorem square_cone (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {w : Fin 6 → Space → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) (pw : ∀ i p, 0 ≤ w i p)
    (rw : ∀ i x y, ‖x‖ = ‖y‖ → w i x = w i y)
    (A : ℝ≥0) (bd : ∀ t ∈ Icc 0 T, ∀ z, M+t*N + |eval χ t z| ≤ A)
    {v : ℝ} (sub : ∀ z, mass w z ≠ 0 → ‖speed m z‖ ≤ v)
    {η : ℝ → ℝ} (e : ContDiff ℝ 1 η) (pos : ∀ s, 0 ≤ η s) (zero : η 0 = 0) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun t => (Entropy.quadratic A).lift (f t - d t)
    let Z := fun t => (2 * (A:ℝ)) • absolute (residual a h δ f d l t)
    (∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, Y t z = (f t z - eval χ t z)^2) ∧
    ∃ (U : Base → ℝ) (F : Base → Space) (J : Base → ℝ),
      Measurable F ∧ Measurable J ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y,
        Project m q (E k p u) (B k p D u) w Y Z U F J t y) ∧
      ∀ x, Lateral.Inputs x T v (fun y => U y * η y.2) (fun y => η y.2 • F y)
        0 (fun y => J y * η y.2 + U y * deriv η y.2) := by
  intro d l Y Z
  obtain ⟨law,g⟩ := r.square_localized pd c s hw kw pw rw A bd
  have b : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, 0 ≤ Y t z :=
    fun t ht => (g t ht).mono fun z hz => hz.symm ▸ sq_nonneg _
  obtain ⟨U,F,J,mf,mj,a1,a2⟩ := law.inputs pm pw b sub
  exact ⟨g,U,F,J,mf,mj,a1,fun x => Spatial.ramp (a2 x) e pos zero⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
