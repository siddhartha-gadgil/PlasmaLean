/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyCone
public import PlasmaLean.Design.CircularMovingGraphWaveZoneCover

/-! # Vacuum light cones on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction


variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r

theorem shrinking_empty (pd : 0 < δ) {b : Space} {l t : ℝ}
    (off : ∀ᵐ z ∂ν, z.1 ∈ closedBall b l → x₀ z = 0)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.1 ∈ closedBall b (l-t) → f t z = 0 := by
  have j := RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T
  have gain : Gain (a.gain h δ) (a.K + ‖δ⁻¹ • (multi h δ).mix 1‖₊) T :=
    ⟨j.joint.add ((δ⁻¹ • (multi h δ).mix 1).continuous.comp continuous_snd),
      fun t ht => (j.lip t ht).add (δ⁻¹ • (multi h δ).mix 1).lipschitzWith⟩
  apply mild_inside m q pm (E k p u) (B k p D u) b l (a.bounded h pd).loss gain
    _ off r.evolution.equation ht
  intro s i
  apply inside_lip b (l-s) (gain.lip s i)
  intro w y
  let A := (closedBall b (l-s))ᶜ
  have v : ∀ᵐ z ∂ν, z.1 ∉ A → w z = 0 := y.mono fun _ e z => e (not_not.mp z)
  have d := RelFiber.lift_support ENNReal.one_ne_top a.joint a.lip a.zero s w
    measurableSet_closedBall.compl v
  have e := (multi h δ).mix_preserves 1 (S := {z | z.1 ∈ A}) v (fun _ _ k => k)
  exact (rotate_off (G := a.spatial) _ d e δ⁻¹).mono fun _ g h => g (not_not.mpr h)

theorem current_cone (pd : 0 < δ) {A : Set Space} {t : ℝ}
    (off : ∀ᵐ z ∂ν, z.1 ∉ A → x₀ z = 0)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, x ∉ cthickening t A → current m q pm (f t) x = 0 := by
  apply WaveZone.ae_local (U := (cthickening t A)ᶜ)
  intro x hx
  obtain ⟨l,lt,dis⟩ := WaveZone.clearance hx
  obtain ⟨d,i,j⟩ := exists_between lt
  have h := r.shrinking_empty pd (b := x) (l := d)
    (off.mono fun _ a z => a (disjoint_left.mp dis (closedBall_subset_ball j z))) ht
  have g := current_support m q pm (f t) (S := (closedBall x (d-t))ᶜ)
    (h.mono fun _ v q => v (not_not.mp q))
  refine ⟨d-t,sub_pos.mpr i,?_⟩
  filter_upwards [ae_restrict_of_ae g,ae_restrict_mem measurableSet_ball] with y e w
  exact e (not_not.mpr (ball_subset_closedBall w))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
