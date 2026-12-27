/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceJensen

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

def residual (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (δ : ℝ) (f y d : ℝ → Total) (t : ℝ) :=
  a.spatial t (f t) - ρ • f t + (multi h δ).generator 1 δ (y t) - d t

theorem deviation_rate (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (pos : ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => b.lift (f v - d v)
    ∃ Z : ℝ, HasDerivAt (fun v => moment φ v (Y v)) Z t ∧
      Z ≤ moment φ t (b.term (f t - d t) (residual a h δ f d l t)) +
        moment (stream m q (E k p u) (B k p D u) φ) t (Y t) := by
  intro d l Y
  have y := (pull_path (Species.streaming m q pm (E k p u) (B k p D u))
    (gain a h δ) r.evolution.equation ht).sub
    (comparator_path m q pm (E k p u) (B k p D u) c s t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - l t =
      residual a h δ f d l t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  have g := b.pulled m q pm (E k p u) (B k p D u) (y:=fun v => f v - d v) y
  refine ⟨_,pulled_probe m q pm (E k p u) (B k p D u) g w j,?_⟩
  exact add_le_add (b.dissipate h pd _ _ ⟨fun i => (w i).continuous,j⟩ t pos rad) le_rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
