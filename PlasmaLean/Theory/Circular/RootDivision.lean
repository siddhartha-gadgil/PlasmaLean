/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.SmoothDivision

/-! # Smooth division by a moving simple root -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {l r : E → ℝ} {z : E} {a : ℝ}

def rootQuot (f : ℝ × E → ℝ) (l : E → ℝ) (x : ℝ × E) :=
  if x.1 = l x.2 then divideFirst (fun y => f (y.1+l y.2,y.2)) (0,x.2)
  else f x / (x.1-l x.2)

theorem rootQuot_mul (h : f (l z,z) = 0) (a : ℝ) :
    (a-l z)*rootQuot f l (a,z) = f (a,z) := by
  by_cases e : a = l z
  · rw [e,sub_self,zero_mul,h]
  simp only [rootQuot,ite_eq_right e]
  field_simp

theorem rootQuot_smooth (cf : ∀ n : ℕ, ContDiffAt ℝ n f (a,z))
    (cl : ∀ n : ℕ, ContDiffAt ℝ n l z)
    (hl : ∀ᶠ y in 𝓝 z, f (l y,y) = 0) (n : ℕ) :
    ContDiffAt ℝ n (rootQuot f l) (a,z) := by
  have dl (j : ℕ) : ContDiffAt ℝ j (fun x : ℝ × E => l x.2) (a,z) :=
    (cl j).comp (a,z) contDiffAt_snd
  by_cases e : a = l z
  · let F := fun x : ℝ × E => f (x.1+l x.2,x.2)
    let S := fun x : ℝ × E => (x.1-l x.2,x.2)
    have cF (j : ℕ) : ContDiffAt ℝ j F (0,z) := by
      have c : ContDiffAt ℝ j (fun x : ℝ × E => (x.1+l x.2,x.2)) (0,z) :=
        (contDiffAt_fst.add ((cl j).comp (0,z) contDiffAt_snd)).prodMk contDiffAt_snd
      exact ContDiffAt.comp (0,z) (by simpa only [zero_add,← e] using cf j :
        ContDiffAt ℝ j f ((0:ℝ)+l z,z)) c
    obtain ⟨reg,eq⟩ := divide_first cF
    have cs : ContDiffAt ℝ n S (a,z) := (contDiffAt_fst.sub (dl n)).prodMk contDiffAt_snd
    have se : S (a,z) = (0,z) := by simp [S,e]
    have h : ContDiffAt ℝ n (divideFirst F ∘ S) (a,z) :=
      (show ContDiffAt ℝ n (divideFirst F) (S (a,z)) by rw [se]; exact reg n).comp _ cs
    apply h.congr_of_eventuallyEq
    have ts : Tendsto S (𝓝 (a,z)) (𝓝 (0,z)) := se ▸ cs.continuousAt.tendsto
    filter_upwards [ts.eventually eq, (continuous_snd.tendsto (a,z)).eventually hl] with x hx hz
    rw [Function.comp_apply,rootQuot]
    split
    · rename_i he; simp [S,he,F]
    · rename_i he
      have fx : F (S x) = f x := by simp [F,S]
      have fz : F (0,(S x).2) = 0 := by simpa [F,S] using hz
      rw [fx,fz,sub_zero,smul_eq_mul] at hx
      exact (div_eq_iff (sub_ne_zero.mpr he)).mpr (hx.trans (mul_comm ..))
  · have hn : a-l z ≠ 0 := sub_ne_zero.mpr e
    have h := (cf n).div (contDiffAt_fst.sub (dl n)) hn
    apply h.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst.sub (dl n).continuousAt).eventually_ne hn] with x hx
    exact ite_eq_right (sub_ne_zero.mp hx)

/-- Both zeros have been removed, with the sign chosen for a positive well. -/
def wellFactor (f : ℝ × E → ℝ) (l r : E → ℝ) (x : ℝ × E) :=
  -rootQuot (rootQuot f l) r x

private theorem other_zero (hl : f (l z,z) = 0) (hr : f (r z,z) = 0) (lt : l z < r z) :
    rootQuot f l (r z,z) = 0 :=
  (mul_eq_zero.mp ((rootQuot_mul hl (r z)).trans hr)).resolve_left (sub_ne_zero.mpr lt.ne')

theorem wellFactor_eq (hl : f (l z,z) = 0) (hr : f (r z,z) = 0) (lt : l z < r z) (t : ℝ) :
    f (t,z) = (t-l z)*(r z-t)*wellFactor f l r (t,z) := by
  unfold wellFactor
  rw [← rootQuot_mul hl,← rootQuot_mul (other_zero hl hr lt)]
  ring

theorem wellFactor_smooth (cf : ∀ n : ℕ, ContDiffAt ℝ n f (a,z))
    (cl : ∀ n : ℕ, ContDiffAt ℝ n l z) (cr : ∀ n : ℕ, ContDiffAt ℝ n r z)
    (roots : ∀ᶠ x in 𝓝 z, f (l x,x) = 0 ∧ f (r x,x) = 0 ∧ l x < r x)
    (n : ℕ) : ContDiffAt ℝ n (wellFactor f l r) (a,z) := by
  have u := rootQuot_smooth cf cl (roots.mono fun _ h => h.1)
  have v : ∀ᶠ x in 𝓝 z, rootQuot f l (r x,x) = 0 :=
    roots.mono fun _ h => other_zero h.1 h.2.1 h.2.2
  exact (rootQuot_smooth u cr v n).neg

theorem wellFactor_pos (hl : f (l z,z) = 0) (hr : f (r z,z) = 0) (lt : l z < r z)
    (hpos : ∀ t ∈ Ioo (l z) (r z), 0 < f (t,z))
    (left : 0 < deriv (fun t => f (t,z)) (l z))
    (right : deriv (fun t => f (t,z)) (r z) < 0)
    (cg : ∀ t ∈ Icc (l z) (r z), ContDiffAt ℝ 1 (wellFactor f l r) (t,z))
    (t : ℝ) (ht : t ∈ Icc (l z) (r z)) : 0 < wellFactor f l r (t,z) := by
  let G := fun u => wellFactor f l r (u,z)
  have dg : DifferentiableAt ℝ G t :=
    ((cg t ht).comp t (f := fun u : ℝ => (u,z)) (by fun_prop)).differentiableAt one_ne_zero
  have d := (((hasDerivAt_id' t).sub_const (l z)).mul
    ((hasDerivAt_const t (r z)).sub (hasDerivAt_id' t))).mul dg.hasDerivAt
  have eq : (fun u => f (u,z)) = ((fun u => u-l z)*((fun _ => r z)-(fun u => u))*G) :=
    funext (wellFactor_eq hl hr lt)
  rw [eq] at left right
  rcases ht.1.eq_or_lt with e|h
  · subst t
    rw [d.deriv] at left
    simp only [Pi.mul_apply,Pi.sub_apply,sub_self,one_mul,zero_mul,add_zero] at left
    exact pos_of_mul_pos_right left (sub_nonneg.mpr lt.le)
  rcases ht.2.eq_or_lt with e|h'
  · subst t
    rw [d.deriv] at right
    simp only [Pi.mul_apply,Pi.sub_apply] at right
    have hp : 0 < (r z-l z)*G (r z) := by linarith
    exact pos_of_mul_pos_right hp (sub_nonneg.mpr lt.le)
  have hp := hpos t ⟨h,h'⟩
  rw [wellFactor_eq hl hr lt] at hp
  exact pos_of_mul_pos_right hp (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h'.le))

end PlasmaLean.Circular
