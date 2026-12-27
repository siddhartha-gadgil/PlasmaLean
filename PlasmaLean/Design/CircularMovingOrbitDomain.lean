/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitSolve

/-! # Banach presentations of dyadic orbit domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Metric
open scoped ContDiff

variable {E F G X Y Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Presented


open Frequency Real
variable [CompleteSpace E] [CompleteSpace F]

/-- Summability of a family of observations on a Banach space is a Banach
domain, also when the underlying observation operator is unbounded. -/
theorem lp_domain {ι : Type} (L : ι → E →L[ℝ] F) (p : ENNReal) [Fact (1 ≤ p)] :
    Presented (fun x => Memℓp (fun j => L j x) p) := by
  have e : (fun x => Memℓp (fun j => L j x) p) =
      (fun x => ∃ v : lp (fun _ : ι => F) p, ∀ j, L j x = v j) := by
    funext x
    apply propext
    constructor
    · exact fun h => ⟨⟨_,h⟩,fun _ => rfl⟩
    · rintro ⟨v,h⟩
      simp_rw [h]
      exact v.memℓp
  rw [e]
  exact matching L (lp.evalCLM ℝ (fun _ : ι => F) p)

/-- Real weighted square sums of bounded measurements. -/
theorem square_domain {ι : Type} (L : ι → E →L[ℝ] F) (w : ι → ℝ) (p : ∀ j, 0 ≤ w j) :
    Presented (fun x => Summable (fun j => w j * ‖L j x‖^2)) := by
  have h := lp_domain (fun j => √(w j) • L j) 2
  have e (x : E) : Memℓp (fun j => (√(w j) • L j) x) 2 ↔
      Summable (fun j => w j * ‖L j x‖^2) := by
    rw [memℓp_gen_iff (by norm_num)]
    simp only [smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),ENNReal.toReal_ofNat,
      Real.rpow_two,mul_pow,sq_sqrt (p _)]
  simpa only [e] using h

/-- Rate domains use bounded rather than square-summable observations. -/
theorem rate_domain (L : ℕ → E →L[ℝ] F) (k : ℕ) :
    Presented (fun x => StepRate k (fun j => L j x)) := by
  have h := lp_domain (fun j => (dyStep j ^ k)⁻¹ • L j) ⊤
  have e (x : E) : Memℓp (fun j => ((dyStep j ^ k)⁻¹ • L j) x) ⊤ ↔
      StepRate k (fun j => L j x) := by
    rw [memℓp_infty_iff]
    have r (j : ℕ) :
        ‖((dyStep j ^ k)⁻¹ • L j) x‖ = ‖L j x‖ / dyStep j ^ k := by
      have hp := dyStep_pos j
      rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
    simp_rw [r]
    constructor
    · rintro ⟨B,b⟩
      refine ⟨max B 0,le_max_right _ _,fun j => (div_le_iff₀ (pow_pos (dyStep_pos j) _)).mp ?_⟩
      exact (b (mem_range_self j)).trans (le_max_left _ _)
    · rintro ⟨C,_,c⟩
      refine ⟨C,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (div_le_iff₀ (pow_pos (dyStep_pos j) _)).mpr (c j)
  simpa only [e] using h

open scoped fwdDiff

omit [CompleteSpace E] [CompleteSpace F] in
theorem delta_apply (A : ℝ → E →L[ℝ] F) (h t : ℝ) (k : ℕ) (x : E) :
    (Δ_[h] ^[k] A t) x = Δ_[h] ^[k] (fun z => A z x) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,sub_apply,ih]

/-- The half-order orbit condition is a Banach regularity space. -/
theorem half_domain (A : ℝ → E →L[ℝ] F) (n : ℕ) :
    Presented (fun x => HalfOrbit n (fun t => A t x)) := by
  simpa only [HalfOrbit,delta_apply] using square_domain
    (fun j : ℕ => Δ_[((2:ℝ)^j)⁻¹] ^[n+1] A 0)
    (fun j => ((2:ℝ)^j)^(2*n+1)) (fun _ => by positivity)

/-- The full collection of shifts appearing in the low-order Leibniz formula
is finite. Each individual shifted rate has a Banach presentation. -/
theorem shifted_domain (A : ℝ → E →L[ℝ] F) (k a : ℕ) :
    Presented (fun x => StepRate k (fun j =>
      Δ_[dyStep j] ^[k] (fun t => A t x) (a • dyStep j))) := by
  simpa only [delta_apply] using rate_domain
    (fun j : ℕ => Δ_[dyStep j] ^[k] A (a • dyStep j)) k

end Presented

open Frequency Fields Real
open Filter Topology

/-- Spectral observation in a pair of half-order domains. This is independent
of any particular deformation equation producing the gradient. -/
theorem trace_banach {U : Set Space} {i : CurvedFace} {e : Plane}
    (T : TangentialTrace U (coordinate i e))
    {P Q : AmbientShift} {n : ℕ} (hn : 4 ≤ n)
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (J : W →L[ℝ] gradientSpace U) (R : W →L[ℝ] ScalarModes),
      Function.Injective J ∧ (∀ v, (HalfOrbit n (fun t => P.pullGradient U t v) ∧
        HalfOrbit n (fun t => Q.pullGradient U t v)) ↔ ∃ w, J w = v) ∧
        ∀ w k, realLoad (synthesis n (R w)) k = T.coeff k (J w) := by
  obtain ⟨W,_,_,_,J,inj,eq⟩ :=
    (Presented.half_domain (P.pullGradient U) n).inter
      (Presented.half_domain (Q.pullGradient U) n)
  obtain ⟨R,r⟩ := Presented.spectral_observation hn (fun k => (T.coeff k).comp J) (fun w => by
    obtain ⟨a,b⟩ := (eq (J w)).mpr ⟨w,rfl⟩
    exact T.realize_half hn mu inv inq hp hq a b)
  exact ⟨W,inferInstance,inferInstance,inferInstance,J,R,inj,eq,r⟩
