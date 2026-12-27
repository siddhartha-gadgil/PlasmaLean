/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceCone

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

theorem deviation_rate (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (pos : ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    let Y := fun v => b.lift (f v - d v)
    ∃ Z : ℝ, HasDerivAt (fun v => moment φ v (Y v)) Z t ∧
      Z ≤ moment φ t (b.term (f t - d t) (residual a h δ f d l t)) +
        moment (stream m q D H φ) t (Y t) := by
  intro d l Y
  have y := (pull_path (Species.streaming m q pm D H)
    (gain a h δ) r ht).sub
    (comparator_path m q pm D H c s t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - l t =
      residual a h δ f d l t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  have g := b.pulled m q pm D H (y:=fun v => f v - d v) y
  refine ⟨_,pulled_probe m q pm D H g w j,?_⟩
  exact add_le_add (b.dissipate h pd _ _ ⟨fun i => (w i).continuous,j⟩ t pos rad) le_rfl


theorem deviation_balance (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (b : Entropy) {S : ℝ} (p : 0 ≤ S) (lt : S ≤ T) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 S, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 S, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    let Y := fun v => b.lift (f v - d v)
    let Z := fun v => lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0)
      (residual a h δ f d l v)
    moment φ S (Y S) ≤ moment φ 0 (Y 0) +
      ∫ v in (0:ℝ)..S, (b.C:ℝ) * moment φ v (Z v) +
        moment (stream m q D H φ) v (Y v) := by
  intro d l Y Z
  have x : Test φ := ⟨fun i => (w i).continuous,j⟩
  have cf := r.cont
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy : Continuous Y := (b.lip.continuous_compLp b.zero).comp (cf.sub cd)
  have ca : Continuous (fun v => a.spatial v (f v)) :=
    (RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T).along cf
  have cr : Continuous (residual a h δ f d l) :=
    ((ca.sub (cf.const_smul ρ)).add (((multi h δ).generator 1 δ).continuous.comp cd)).sub cl
  have cz : Continuous Z :=
    (lipschitzWith_one_norm.continuous_compLp (norm_zero : ‖(0:ℝ)‖ = 0)).comp cr
  refine rate_integrate p (x.continuous_moment cy)
    (((x.continuous_moment cz).const_mul (b.C:ℝ)).add
      ((stream_test m q D H w j pm).continuous_moment cy)) ?_
  intro t ht
  obtain ⟨v,i,g⟩ := deviation_rate r b pd c s w j ⟨ht.1,ht.2.trans_le lt⟩ (pos t ht) (rad t ht)
  exact ⟨v,i,g.trans (add_le_add (b.term_bound _ _ x _ (pos t ht)) le_rfl)⟩


theorem residual_cont (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    {d l : ℝ → Total} (cd : Continuous d) (cl : Continuous l) :
    Continuous (residual a h δ f d l) := by
  have cf := r.cont
  have ca : Continuous (fun v => a.spatial v (f v)) :=
    (RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T).along cf
  exact ((ca.sub (cf.const_smul ρ)).add (((multi h δ).generator 1 δ).continuous.comp cd)).sub cl

/-- Exact local Kato inequality after angular dissipation. -/
theorem kato (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    {S : ℝ} (p : 0 ≤ S) (lt : S ≤ T) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 S, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 S, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    let Y := fun v => absolute (f v - d v)
    let Z := fun v => absolute (residual a h δ f d l v)
    moment φ S (Y S) ≤ moment φ 0 (Y 0) +
      (∫ v in (0:ℝ)..S, moment φ v (Z v)) +
      ∫ v in (0:ℝ)..S, moment (stream m q D H φ) v (Y v) := by
  intro d l Y Z
  have x : Test φ := ⟨fun i => (w i).continuous,j⟩
  have y := stream_test m q D H w j pm
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy := r.cont.sub cd
  have cz : Continuous Z := absolute_cont.comp (residual_cont r cd cl)
  refine le_of_tendsto_of_tendsto' (x.mod_moment S (f S - d S))
    (((x.mod_moment 0 (f 0 - d 0)).add_const _).add (y.mod_integral cy p)) ?_
  intro n
  have g := deviation_balance r (modE n) p lt pd c s w j pos rad
  dsimp only at g
  simp only [show ((modE n).C:ℝ) = 1 by rfl,one_mul] at g
  erw [intervalIntegral.integral_add ((x.continuous_moment cz).intervalIntegrable ..)
    ((y.continuous_moment (((modE n).lip.continuous_compLp (modE n).zero).comp cy)).intervalIntegrable ..),
    ← add_assoc] at g
  exact g


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
