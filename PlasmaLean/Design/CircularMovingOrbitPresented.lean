/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitActive

/-! # Banach presentation of high-order coefficient bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency

open BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set Space}


variable {L V : Set Space} {P : AmbientShift}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem rate_eq {k : ℕ} (v : ℕ → E) : StepRate k v ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖v j‖^2 ≤ C * (dyStep j^k)^2 := by
  constructor
  · rintro ⟨C,_,h⟩
    exact ⟨C^2,by positivity,fun j => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h j) _⟩
  · rintro ⟨C,p,h⟩
    refine ⟨√C,by positivity,fun j => ?_⟩
    have s := dyStep_pos j
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt p]
    exact h j

private theorem dy_cost_presented (cp : IsCompact L) (k : ℕ) (hk : k ≤ 19)
    (A : ℕ → AmbientField E →L[ℝ] AmbientField E) :
    Presented (fun f => DyCost 18 k L (fun j => ⇑(A j f))) := by
  have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
  let M (j : ℕ) := (BoundedContinuousFunction.toLp 2 (volume.restrict L) ℝ).comp (A j)
  have e (f : AmbientField E) (j) : ‖M j f‖^2 = ∫ x in L, ‖A j f x‖^2 := by
    rw [lp_two_mass]
    apply integral_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict L) ℝ
      (A j f)] with x hx
    exact congrArg (fun z : E => ‖z‖^2) hx
  rcases le_or_gt k 18 with h|h
  · have q : (fun f => DyCost 18 k L (fun j => ⇑(A j f))) =
        (fun f => StepRate k (fun j => M j f)) := by
      funext f
      rw [rate_eq]
      simp_rw [e]
      exact propext ⟨fun a => a.low h,fun a =>
        ⟨fun j => (A j f).continuous,fun _ => a,fun b => by omega⟩⟩
    rw [q]
    exact Presented.rate_domain M k
  · have q : (fun f => DyCost 18 k L (fun j => ⇑(A j f))) =
        (fun f => Summable (fun j => ((2:ℝ)^j)^(2*18+1) * ‖M j f‖^2)) := by
      funext f
      simp_rw [e]
      exact propext ⟨fun a => a.top (by omega),fun a =>
        ⟨fun j => (A j f).continuous,fun b => by omega,fun _ => a⟩⟩
    rw [q]
    exact Presented.square_domain M _ (by intro; positivity)

private theorem uniform_presented (V : Set Space) (k : ℕ)
    (A : ℕ → AmbientField E →L[ℝ] AmbientField E) :
    Presented (fun f => UniformStep k V (fun j => ⇑(A j f))) := by
  let M (p : ℕ × ↥V) := (dyStep p.1 ^ k)⁻¹ •
    ((evalCLM ℝ p.2.val : AmbientField E →L[ℝ] E).comp (A p.1))
  have e (p : ℕ × ↥V) (f : AmbientField E) :
      ‖M p f‖ = ‖A p.1 f p.2.val‖ / dyStep p.1 ^ k := by
    have hp := dyStep_pos p.1
    rw [div_eq_inv_mul]
    simp only [M,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity :
      0 ≤ (dyStep p.1^k)⁻¹),ContinuousLinearMap.comp_apply,evalCLM_apply]
  have r (f : AmbientField E) : Memℓp (fun p => M p f) ⊤ ↔
      UniformStep k V (fun j => ⇑(A j f)) := by
    rw [memℓp_infty_iff]
    simp_rw [e]
    constructor
    · rintro ⟨B,b⟩
      refine ⟨max B 0,le_max_right _ _,fun j x hx =>
        (div_le_iff₀ (pow_pos (dyStep_pos j) _)).mp ?_⟩
      exact (b (mem_range_self (j,⟨x,hx⟩))).trans (le_max_left _ _)
    · rintro ⟨B,_,b⟩
      refine ⟨B,?_⟩
      rintro _ ⟨⟨j,x⟩,rfl⟩
      exact (div_le_iff₀ (pow_pos (dyStep_pos j) _)).mpr (b _ _ x.property)
  simpa only [r] using Presented.lp_domain M ⊤

omit [CompleteSpace E] in
private theorem finite_all (n : ℕ) (S : ℕ → E → Prop)
    (h : ∀ i ≤ n, Presented (S i)) : Presented (fun x => ∀ i ≤ n, S i x) := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have e : (fun x => ∀ i ≤ n+1, S i x) = (fun x => (∀ i ≤ n, S i x) ∧ S (n+1) x) := by
      funext x
      exact propext ⟨fun a => ⟨fun _ l => a _ (by omega),a _ le_rfl⟩,
        fun a i l => (Nat.eq_or_lt_of_le l).elim (fun b => b.symm ▸ a.2)
          (fun b => a.1 i (by omega))⟩
    rw [e]
    exact (ih (fun i l => h i (by omega))).inter (h _ le_rfl)

omit [CompleteSpace E] in
private theorem finite_triangle (S : ℕ → ℕ → E → Prop)
    (h : ∀ k r, k+r ≤ 19 → Presented (S k r)) :
    Presented (fun x => ∀ k r, k+r ≤ 19 → S k r x) := by
  have e : (fun x => ∀ k r, k+r ≤ 19 → S k r x) =
      (fun x => ∀ k ≤ 19, ∀ r ≤ 19-k, S k r x) := by
    funext x
    exact propext ⟨fun a k _ r _ => a k r (by omega),
      fun a k r _ => a k (by omega) r (by omega)⟩
  rw [e]
  exact finite_all _ _ fun k _ => finite_all _ _ fun r _ => h _ _ (by omega)

/-- The translated estimates on a compact set, together with uniform estimates
on a fixed regular subset, define an embedded Banach space. -/
theorem active_presented (cp : IsCompact L) (V : Set Space) (P : AmbientShift) :
    Presented (ActiveField (E := E) L V P) := by
  let A (t : ℝ) : AmbientField E →L[ℝ] AmbientField E :=
    compContinuousCLM E ℝ ⟨P.move t,(P.regular t).continuous⟩
  let B (k r j : ℕ) := Δ_[dyStep j] ^[k] A (r • dyStep j)
  have b (k r j : ℕ) (f : AmbientField E) : ⇑(B k r j f) =
      fun x => Δ_[dyStep j] ^[k] (fun t => f (P.move t x)) (r • dyStep j) := by
    funext x
    unfold B
    rw [Presented.delta_apply]
    suffices ∀ z, (Δ_[dyStep j] ^[k] (fun t => A t f) z) x =
        Δ_[dyStep j] ^[k] (fun t => f (P.move t x)) z from this _
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro z
      simp only [Function.iterate_succ_apply',fwdDiff,sub_apply,ih]
  let C (k r : ℕ) (f : AmbientField E) := DyCost 18 k L (fun j => ⇑(B k r j f))
  let D (k r : ℕ) (f : AmbientField E) := UniformStep k V (fun j => ⇑(B k r j f))
  have e : ActiveField (E := E) L V P = (fun f => FiniteField L 14 f ∧
      (∀ k r, k+r ≤ 19 → C k r f) ∧ (∀ k r, k+r ≤ 19 → D k r f)) := by
    funext f
    simp only [C,D,b]
    exact propext ⟨fun a => ⟨a.base,a.cost,a.away⟩,fun ⟨a,d,g⟩ => ⟨a,d,g⟩⟩
  rw [e]
  exact (field_presented cp _).inter
    ((finite_triangle C (fun k r _ => dy_cost_presented cp k (by omega) (B k r))).inter
      (finite_triangle D (fun k r _ => uniform_presented V k (B k r))))
