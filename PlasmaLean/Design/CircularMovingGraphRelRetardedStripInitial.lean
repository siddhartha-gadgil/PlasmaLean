/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedStripBands

/-! # Uniform strip bounds on retarded spheres -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open Rel.Kernel.Local.Reaction

variable {n x : Space} {d t ε L C B : ℝ} {K : Space → ℝ} {a : Ray → Profile}
    {f : Phase → ℝ}

theorem initial_strip (hn : ‖n‖ = 1) (c : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (pe : 0 ≤ ε)
    (ik : Integrable K) (nk : (∫ y, |K y|) ≤ 1) (sk : ∀ y ∉ closedBall x ε, K y = 0)
    (pc : 0 ≤ C) (pb : 0 ≤ B)
    (ba : ∀ w i p, p ∈ closedBall 0 L → ‖a w i p‖ ≤ B)
    (bf : ∀ᵐ z ∂ν, ‖f z‖ ≤ C)
    (pf : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    (sf : ∀ᵐ z ∂ν, z.1 ∈ closedBall x (t+ε) → d < |⟪z.1,n⟫-c| → f z = 0) :
    ‖∫ w : Ray, ∫ z, f z * eval (rayTest K t w (a w)) 0 z ∂ν ∂sphereLaw‖ ≤
      4*π*(d+ε)*(Species.μ.real (allSlots L) * (C*B)) := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    simp only [eval,rayTest,sub_zero,zero_mul,mul_zero,integral_zero,norm_zero]
    positivity
  apply strip_integral hn (⟪x,n⟫-c) (add_nonneg hd pe) ht (by positivity)
  · intro w
    have me : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
    have i : IntegrableOn (fun _ => t*(C*B)) (allSlots L) Species.μ :=
      integrableOn_const (allSlots_finite L)
    refine (norm_integral_le_of_norm_le
      ((ik.abs.comp_sub_right (t • (w:Space))).mul_prod (i.integrable_indicator me)) ?_).trans ?_
    · filter_upwards [pf,bf] with z hz bz
      by_cases l : z.2.2 ∈ closedBall (0:Space) L
      · rw [indicator_of_mem (show z.2 ∈ allSlots L from ⟨mem_univ _,l⟩)]
        simp only [eval,rayTest,sub_zero,norm_mul,Real.norm_of_nonneg ht.le]
        exact (mul_le_mul bz (mul_le_mul_of_nonneg_left (ba w z.2.1 _ l) (by positivity))
          (by positivity) pc).trans (by rw [Real.norm_eq_abs (K _)]; exact le_of_eq (by ring))
      simp [hz l,indicator_of_notMem (show z.2 ∉ allSlots L from fun g => l g.2)]
    change (∫ z : Phase, |K (z.1 - t • (w:Space))| *
      (allSlots L).indicator (fun _ => t*(C*B)) z.2 ∂volume.prod Species.μ) ≤ _
    rw [integral_prod_mul (fun y => |K (y - t • (w:Space))|),
      integral_sub_right_eq_self (fun y => |K y|),integral_indicator me,setIntegral_const,smul_eq_mul]
    exact (mul_le_of_le_one_left (by positivity) nk).trans_eq (by ring)
  intro w hw
  apply integral_eq_zero_of_ae
  filter_upwards [sf] with z hz
  simp only [eval,rayTest,sub_zero,Pi.zero_apply]
  by_cases h : z.1 - t • (w:Space) ∈ closedBall x ε
  · have r := mem_closedBall_iff_norm.mp h
    have j : ‖t • (w:Space)‖ = t := by rw [norm_smul,ray_norm,Real.norm_of_nonneg ht.le,mul_one]
    have l : z.1 ∈ closedBall x (t+ε) := by
      rw [mem_closedBall_iff_norm,show z.1-x = t • (w:Space) + (z.1 - t • (w:Space)-x) by abel]
      exact (norm_add_le _ _).trans (add_le_add j.le r)
    have a : |⟪z.1 - t • (w:Space)-x,n⟫| ≤ ε := (abs_real_inner_le_norm (z.1 - t • (w:Space)-x) n).trans (by rw [hn,mul_one]; exact r)
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left] at a
    have u : d < |⟪z.1,n⟫-c| := by
      by_contra! q
      apply hw
      change |⟪x,n⟫-c+t*⟪(w:Space),n⟫| ≤ d+ε
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp q,abs_le.mp a])
    rw [hz l u,zero_mul]
  rw [sk _ h,mul_zero,zero_mul,mul_zero]

/-- On a fixed momentum cap the constant is independent of the plane,
the kernel, the vertex, and the radius of the sphere. -/
theorem initial_uniform {m : Fin 6 → ℝ} {b : Symbol} (pm : ∀ i, 0 < m i)
    (e : Smooth b) (L : ℝ) (pc : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {n x : Space} {d t ε : ℝ} {K : Space → ℝ} {f : Phase → ℝ},
      ‖n‖ = 1 → ∀ c : ℝ, 0 ≤ d → 0 ≤ t → 0 ≤ ε →
      Integrable K → (∫ y, |K y|) ≤ 1 → (∀ y ∉ closedBall x ε, K y = 0) →
      (∀ᵐ z ∂ν, ‖f z‖ ≤ C) →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) →
      (∀ᵐ z ∂ν, z.1 ∈ closedBall x (t+ε) → d < |⟪z.1,n⟫-c| → f z = 0) →
      ‖∫ w : Ray, ∫ z, f z * eval (rayTest K t w (multiplier m b w)) 0 z ∂ν ∂sphereLaw‖ ≤
        M * (d+ε) := by
  choose D h using fun i => ((isCompact_sphere (0:Space) 1).prod
    (isCompact_closedBall (0:Space) L)).exists_bound_of_continuousOn
      (normal_smooth pm e i).continuous.continuousOn
  let R := ∑ i, |D i|
  have pr : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bd (w : Ray) (i : Fin 6) (p : Space) (l : p ∈ closedBall 0 L) :
      ‖multiplier m b w i p‖ ≤ R := (h i (w,p) ⟨w.property,l⟩).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f:=fun j => |D j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  refine ⟨4*π*(Species.μ.real (allSlots L) * (C*R)),by positivity,?_⟩
  intro n x d t ε K f hn c hd ht pe ik nk sk bf pf sf
  exact (initial_strip (a:=fun w => multiplier m b w)
    hn c hd ht pe ik nk sk pc pr bd bf pf sf).trans_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
