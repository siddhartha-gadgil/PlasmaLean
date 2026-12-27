/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceLimit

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

theorem residual_cont (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    {d l : ℝ → Total} (cd : Continuous d) (cl : Continuous l) :
    Continuous (residual a h δ f d l) := by
  have cf := r.evolution.equation.cont
  have ca : Continuous (fun v => a.spatial v (f v)) :=
    (RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T).along cf
  exact ((ca.sub (cf.const_smul ρ)).add (((multi h δ).generator 1 δ).continuous.comp cd)).sub cl

/-- Exact local Kato inequality after angular dissipation. -/
theorem kato (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 T, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => absolute (f v - d v)
    let Z := fun v => absolute (residual a h δ f d l v)
    moment φ T (Y T) ≤ moment φ 0 (Y 0) +
      (∫ v in (0:ℝ)..T, moment φ v (Z v)) +
      ∫ v in (0:ℝ)..T, moment (stream m q (E k p u) (B k p D u) φ) v (Y v) := by
  intro d l Y Z
  have x : Test φ := ⟨fun i => (w i).continuous,j⟩
  have y := stream_test m q (E k p u) (B k p D u) w j pm
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy := r.evolution.equation.cont.sub cd
  have cz : Continuous Z := absolute_cont.comp (r.residual_cont cd cl)
  refine le_of_tendsto_of_tendsto' (x.mod_moment T (f T - d T))
    (((x.mod_moment 0 (f 0 - d 0)).add_const _).add (y.mod_integral cy p)) ?_
  intro n
  have g := r.deviation_balance (modE n) pd c s w j pos rad
  dsimp only at g
  simp only [show ((modE n).C:ℝ) = 1 by rfl,one_mul] at g
  erw [intervalIntegral.integral_add ((x.continuous_moment cz).intervalIntegrable ..)
    ((y.continuous_moment (((modE n).lip.continuous_compLp (modE n).zero).comp cy)).intervalIntegrable ..),
    ← add_assoc] at g
  exact g

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
