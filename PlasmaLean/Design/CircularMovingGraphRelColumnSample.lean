/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapSample

/-! # Simultaneous tested kinetic limits with prescribed Lorentz fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {q m : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {T ρ M N P δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source q (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {p : ∀ n, 0 ≤ T n} {Q₁ Q₂ : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {f : ℕ → ℝ → Total}

variable {S L C : ℝ} {s : Sensors} {P' : Parameters}

theorem KineticPath.sample
    (r : ∀ n, KineticPath (a n) h m pm (p n) (Q₁ n) (Q₂ n) (δ n) (x₀ n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (cf : ∀ n, M n+T n*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T n*N n)+N n ≤ C)
    (pl : 0 < L)
    (off : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ T n)
    (box : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P'.A (f n t))
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) (center : ℕ → Space)
    (loc : ∀ d : ℝ, 0 ≤ d → ∃ J : ℝ, ∀ n t, t ∈ Icc 0 (T n) →
      (∫ x in ball (center n) d, ‖(Q₁ n).val t x‖^2) +
      (∫ x in ball (center n) d, ‖(Q₂ n).val t x‖^2) ≤ J) :
    ∃ F z g, Sample T f S L C center s P' F z g := by
  obtain ⟨F,u,j⟩ := KineticPath.throughout r ct pr pd cf ca pl off ps reach
  obtain ⟨z,hz,g,v,w,k⟩ := j center loc
  have o := Observations.throughout_of_caps (c := center) box fuel reach hz
    (fun i n => (u i n).1) (fun i n => (u i n).2.2.1) v w
  exact ⟨F,z,g,hz,reach,off,fun i n => (u i n).1,fun i n => (u i n).2.1,
    fun i n => (u i n).2.2.1,fun i n => (u i n).2.2.2,v,w,k,o,o.regional fast outer⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
