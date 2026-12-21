/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalPeriod
public import PlasmaLean.Design.CircularDominatedContact
public import PlasmaLean.Design.CircularEikonalTrace

/-! # The maximal Lipschitz pressure period and comparison with classical data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {K B X : ℝ × ℝ → Space} {m t l : ℝ}

theorem TraceForm.allowed (x : TraceForm K X 1 m)
    (le : ∀ q, ‖X q‖^2 ≤ ‖B q‖^2+2*t) : Allowed (pressureMetric K B t) m := by
  obtain ⟨_,_,_,_,F,cf,fx,ft,dual⟩ := x
  refine ⟨F,dominated_of_derivative (cf.differentiable (by norm_num)) ?_,fx,ft⟩
  intro q v
  rw [← dual,pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (le q)) (norm_nonneg _))

theorem Allowed.compare (h : Allowed (pressureMetric K B t) m)
    (ca : Continuous (pressureMetric K B t)) (x : TraceForm K X 1 l) (hl : 0 < l)
    (nz : ∀ q, 0 < ‖B q‖^2+2*t) (ge : ∀ q, ‖B q‖^2+2*t ≤ ‖X q‖^2) : m ≤ l := by
  obtain ⟨F,hf,fx,ft⟩ := h
  obtain ⟨_,_,_,tan,H,ch,hx,ht,dual⟩ := x
  obtain ⟨q,le⟩ := dominated_contact ca hf fx ft (ch.differentiable (by norm_num)) hx ht hl
  obtain ⟨v,hv⟩ := tan q
  have e := le v
  rw [← dual,pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),
    hv,real_inner_self_eq_norm_sq] at e
  have a := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,ge q⟩
  have b := e.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  rw [← sq] at b
  have pos := (nz q).trans_le (ge q)
  exact (div_le_one hl).mp (le_of_mul_le_mul_right (b.trans (one_mul _).symm.le) pos)

theorem TraceForm.critical (emb : EmbeddedTorus R z)
    (b : TraceForm (torusMap R z) B 1 m) (ht : 0 ≤ t) :
    let K := torusMap R z
    let A := pressureMetric K B t
    IsGreatest {l | Allowed A l} (criticalPeriod A) ∧ m ≤ criticalPeriod A ∧
      LipschitzTrace K B t (criticalPeriod A) ∧ LipschitzTrace K B t m := by
  intro K A
  obtain ⟨ca,px,pt,H,dom,hx,hy⟩ := pressureMetric_regular emb b ht
  have init : Allowed A m := ⟨H,dom,hx,hy⟩
  have best := critical_attained ca px pt init
  obtain ⟨F,h,fx,fy⟩ := best.1
  exact ⟨best,best.2 init,lipschitz_trace emb ht ca px pt h fx fy,
    lipschitz_trace emb ht ca px pt dom hx hy⟩

theorem ExactPressureTrace.critical (x : ExactPressureTrace (torusMap R z) B X t l)
    (emb : EmbeddedTorus R z) (b : TraceForm (torusMap R z) B 1 m) (ht : 0 < t) :
    l = criticalPeriod (pressureMetric (torusMap R z) B t) := by
  have best := (b.critical emb ht.le).1
  have h : Allowed (pressureMetric (torusMap R z) B t) _ := best.1
  exact le_antisymm (best.2 (x.1.allowed (fun q => (x.2.2 q).le)))
    (h.compare (pressureMetric_regular emb b ht.le).1 x.1 x.2.1
      (fun q => by positivity) (fun q => (x.2.2 q).ge))

theorem TraceForm.critical_gt (emb : EmbeddedTorus R z)
    (b : TraceForm (torusMap R z) B 1 m) (ht : 0 < t) (hm : 0 < m) :
    m < criticalPeriod (pressureMetric (torusMap R z) B t) := by
  obtain ⟨M,pm,bound⟩ := periodic_bound b.1.continuous b.2.1 b.2.2.1
  let a := √(1+2*t/M)
  have pa : 1 < a := (Real.lt_sqrt zero_le_one).mpr (by
    rw [one_pow]; exact lt_add_of_pos_right _ (by positivity))
  apply lt_of_lt_of_le (lt_mul_of_one_lt_left hm pa)
  apply (b.critical emb ht.le).1.2
  apply (b.smul a).allowed
  intro q
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,show a^2 = 1+2*t/M from
    Real.sq_sqrt (by positivity),add_mul,one_mul]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (bound q)
    (by positivity : 0 ≤ 2*t/M)).trans_eq (div_mul_cancel₀ _ pm.ne')) _

theorem IrrationalTorus.critical_trace {ι : ℝ} (h : IrrationalTorus p R z ι)
    (hh : IsHarmonic p) (ht : 0 < t) :
    let K := torusMap R z
    let B := target p ∘ K
    let l := criticalPeriod (pressureMetric K B t)
    4*π < l ∧ LipschitzTrace K B t l ∧ LipschitzTrace K B t (4*π) ∧
      ∀ Y u, ExactPressureTrace K B Y t u → u = l := by
  intro K B l
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  obtain ⟨_,_,best,seed⟩ := b.critical emb ht.le
  exact ⟨b.critical_gt emb ht (by positivity),best,seed,fun _ _ y => y.critical emb b ht⟩

end PlasmaLean.Circular.Construction.Flow
