/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumAdjoint

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

def rotated (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (φ : Weight) : Weight :=
  fun i z => Average.jumps (rate i) δ (fun v => φ i (z.1,z.2.1,v)) z.2.2

theorem split_source {φ : Weight} (w : Test φ) (t : ℝ) (y : Total) :
    moment φ t (a.net h δ t y) = moment φ t (a.spatial t y - ρ • y) +
      moment (rotated rate δ φ) t y := by
  obtain ⟨C,b⟩ := w.bound
  have v (z) : ‖eval φ t z‖ ≤ C := by simpa using b t z
  let Y := multi h δ
  unfold moment
  rw [Source.net,a.split,← show (∫ z, Y.generator 1 δ y z * eval φ t z ∂ν) =
    ∫ z, y z * eval (rotated rate δ φ) t z ∂ν from
      adjoint Y (multi_paired h δ) δ (w.eval_cont t) v y,
    ← integral_add (against (w.eval_cont t) v _) (against (w.eval_cont t) v _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (a.spatial t y - ρ • y) (Y.generator 1 δ y)] with z e
  rw [e,Pi.add_apply,add_mul]

/-- The kinetic part of velocity averaging uses only the weak equation,
the phase ceiling and time continuity. It applies to both Maxwell closures. -/
structure KineticPath (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (p : 0 ≤ T) (Q₁ Q₂ : Flight.Field)
    (δ : ℝ) (x₀ : Total) (f : ℝ → Total) : Prop where
  cont : Continuous f
  box : ∀ t ∈ Icc 0 T, Box (M+t*N) (f t)
  compact_identity : ∀ {φ : Weight}, (∀ i, ContDiff ℝ 1 (φ i)) →
    (∀ i, HasCompactSupport (φ i)) → ∀ {t}, t ∈ Icc 0 T →
    moment φ t (f t) = moment φ 0 x₀ + ∫ v in (0:ℝ)..t,
      moment φ v (a.net h δ v (f v)) + moment (stream m q Q₁ Q₂ φ) v (f v)

include r in
theorem kineticPath : KineticPath a h m pm p (E k p u) (B k p D u) δ x₀ f :=
  ⟨r.evolution.equation.cont,r.evolution.box,fun {_} c w {_} ht => r.compact_identity c w ht⟩

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.interior_test {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (w : ∀ i, HasCompactSupport (φ i)) (z : ∀ i y, φ i (0,y) = 0)
    (e : ∀ i y, φ i (T,y) = 0) :
    (∫ t in (0:ℝ)..T,
      (moment φ t (a.spatial t (f t) - ρ • f t) + moment (rotated rate δ φ) t (f t)) +
        moment (stream m q Q₁ Q₂ φ) t (f t)) = 0 := by
  have d : Test φ := ⟨fun i => (c i).continuous,w⟩
  have j := w₀.compact_identity c w (right_mem_Icc.mpr p)
  have l : moment φ T (f T) = 0 := by simp [moment,eval,e]
  have g : moment φ 0 x₀ = 0 := by simp [moment,eval,z]
  rw [l,g,zero_add] at j
  simp_rw [split_source d (a:=a) (h:=h) (δ:=δ)] at j
  exact j.symm

end

include r in
theorem interior_test {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (w : ∀ i, HasCompactSupport (φ i)) (z : ∀ i y, φ i (0,y) = 0)
    (e : ∀ i y, φ i (T,y) = 0) :
    (∫ t in (0:ℝ)..T,
      (moment φ t (a.spatial t (f t) - ρ • f t) + moment (rotated rate δ φ) t (f t)) +
        moment (stream m q (E k p u) (B k p D u) φ) t (f t)) = 0 :=
  r.kineticPath.interior_test c w z e

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
