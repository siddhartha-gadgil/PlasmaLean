/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceKato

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

/-- Physical squared discrepancy with the pulse box and a compact comparator. -/
theorem square_balance (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 T, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q))
    (A : ℝ≥0) (bd : ∀ t ∈ Icc 0 T, ∀ z, M+t*N + |eval χ t z| ≤ A) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Z := fun v => absolute (residual a h δ f d l v)
    ∃ Y : ℝ → Total, Continuous Y ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, Y t z = (f t z - eval χ t z)^2) ∧
      moment φ T (Y T) ≤ moment φ 0 (Y 0) +
        ∫ v in (0:ℝ)..T, 2 * (A:ℝ) * moment φ v (Z v) +
          moment (stream m q (E k p u) (B k p D u) φ) v (Y v) := by
  intro d l Z
  let b := Entropy.quadratic A
  have cd : Continuous d := Test.density_cont _
  refine ⟨fun t => b.lift (f t - d t),(b.lip.continuous_compLp b.zero).comp
    (r.evolution.equation.cont.sub cd),?_,r.deviation_balance b pd c s w j pos rad⟩
  intro t ht
  have e : Test χ := ⟨fun i => (c i).continuous,s⟩
  filter_upwards [r.evolution.box t ht,e.density_ae t,Lp.coeFn_sub (f t) (d t),
    b.lift_ae (f t - d t)] with z h1 h2 h3 h4
  change d t z = _ at h2
  rw [h4,h3,Pi.sub_apply,h2]
  apply Entropy.quadratic_val
  refine (abs_sub _ _).trans ((add_le_add ?_ le_rfl).trans (bd t ht z))
  rw [abs_of_nonneg h1.1]
  exact h1.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
