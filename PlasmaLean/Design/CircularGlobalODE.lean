/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.CrossedFieldOrbit
public import PlasmaLean.Design.CircularLiouville

/-! # Global time maps for the Lorentz equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.GlobalODE

open Set Liouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

/-- Two complete trajectories stay in a common compact set on each bounded interval. -/
theorem unique (hf : ContDiff ℝ 1 f) {u v : ℝ → E}
    (du : ∀ t, HasDerivAt u (f (u t)) t) (dv : ∀ t, HasDerivAt v (f (v t)) t)
    (h : u 0 = v 0) : u = v := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  funext t
  let T := |t|+1
  have p : 0 < T := by unfold T; positivity
  let I := Icc (-T) T
  let K := (u '' I) ∪ (v '' I)
  have ck : IsCompact K := (isCompact_Icc.image cu).union (isCompact_Icc.image cv)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ck
    hf.locallyLipschitz.locallyLipschitzOn
  have e := ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hL) (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr p,p⟩)
    cu.continuousOn (fun s _ => du s)
    (fun s hs => Or.inl (mem_image_of_mem u (Ioo_subset_Icc_self hs)))
    cv.continuousOn (fun s _ => dv s)
    (fun s hs => Or.inr (mem_image_of_mem v (Ioo_subset_Icc_self hs))) h
  exact e (show t ∈ I from abs_le.mp (by unfold T; linarith))

/-- Existence and invertibility without a uniform bound on the spatial derivative of f. -/
theorem flow [ProperSpace E] (hf : ContDiff ℝ 1 f) {K C : ℝ}
    (hgrow : ∀ z, ‖f z‖ ≤ K * ‖z‖ + C) :
    ∃ φ : ℝ → E → E, (∀ x, φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t) ∧
      ∀ t, Function.Bijective (φ t) := by
  choose X start ode using Kinetic.exists_global_of_linear_growth hf hgrow
  have inv (t : ℝ) (x : E) : X (X x t) (-t) = x := by
    have d (s : ℝ) : HasDerivAt (fun u => X x (u+t)) (f (X x (s+t))) s := by
      simpa [Function.comp_def] using (ode x (s+t)).scomp s ((hasDerivAt_id' s).add_const t)
    have e := unique hf (ode (X x t)) d (by simp [start])
    rw [e]
    simp [start]
  refine ⟨fun t x => X x t,start,ode,fun t => ?_⟩
  exact ⟨fun x y e => by change X x t = X y t at e; rw [← inv t x,← inv t y,e],fun x => ⟨X x (-t),by simpa using inv (-t) x⟩⟩

variable {B : (Fin 3 → ℝ) → Fin 3 → ℝ}

theorem lorentz_c1 (k : ℝ) (hb : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (lorentz k B) := by
  have cd (i : Fin 6) : ContDiff ℝ 1 (fun x : Phase => x i) := contDiff_apply ℝ _ _
  have pos : ContDiff ℝ 1 (fun x : Phase => ![x 0,x 1,x 2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact cd 0
    · exact cd 1
    · exact cd 2
  have field := contDiff_pi.mp (hb.comp pos)
  simp only [Function.comp_def] at field
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact cd 3
  · exact cd 4
  · exact cd 5
  · exact (contDiff_const (c := k)).mul (((cd 4).mul (field 2)).sub ((cd 5).mul (field 1)))
  · exact (contDiff_const (c := k)).mul (((cd 5).mul (field 0)).sub ((cd 3).mul (field 2)))
  · exact (contDiff_const (c := k)).mul (((cd 3).mul (field 1)).sub ((cd 4).mul (field 0)))

theorem lorentz_flow (k : ℝ) (hb : ContDiff ℝ 1 B) {M : ℝ} (bound : ∀ x, ‖B x‖ ≤ M) :
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun u => φ u x) (lorentz k B (φ t x)) t) ∧
      ∀ t, Function.Bijective (φ t) := by
  apply flow (K := 1 + |k| * (2*M)) (C := 0) (lorentz_c1 k hb)
  intro x
  have pm := (norm_nonneg _).trans (bound 0)
  rw [add_zero,pi_norm_le_iff_of_nonneg (by positivity)]
  have v (i : Fin 6) : ‖x i‖ ≤ (1 + |k| * (2*M)) * ‖x‖ :=
    (norm_le_pi_norm x i).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity))
  let b := B ![x 0,x 1,x 2]
  have prod (i : Fin 6) (j : Fin 3) : ‖x i*b j‖ ≤ ‖x‖ * M := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) ((norm_le_pi_norm b j).trans (bound _))
      (norm_nonneg _) (norm_nonneg _)
  have a (i j : Fin 6) (l m : Fin 3) :
      ‖k*(x i*b l - x j*b m)‖ ≤ (1 + |k| * (2*M)) * ‖x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (prod i l) (prod j m))) (abs_nonneg k)
    exact h.trans (by linarith [norm_nonneg x])
  intro i
  fin_cases i
  · exact v 3
  · exact v 4
  · exact v 5
  · exact a 4 5 2 1
  · exact a 5 3 0 2
  · exact a 3 4 1 0

end PlasmaLean.Circular.GlobalODE
