/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.RootDivision
public import PlasmaLean.Theory.Circular.PhaseSmooth

/-! # Smoothness of a weighted square-root integral with moving endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {l r : E → ℝ} {z : E} {a : ℝ}

omit [NormedSpace ℝ E] in
/-- Uniformize a local assertion over a moving closed interval. -/
theorem moving_interval {P : ℝ × E → Prop} (lt : l z < r z)
    (cl : ContinuousAt l z) (cr : ContinuousAt r z)
    (h : ∀ t ∈ Icc (l z) (r z), ∀ᶠ p in 𝓝 (t,z), P p) :
    ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (l x) (r x), P (t,x) := by
  let L := fun p : ℝ × E => (l p.2 + p.1*(r p.2-l p.2),p.2)
  have sub : Icc (0:ℝ) 1 ×ˢ {z} ⊆ interior {p | P (L p)} := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x = z at hx
    subst x
    have c : ContinuousAt L (t,z) := by
      have a := cl.comp (f := Prod.snd) (x := (t,z)) continuousAt_snd
      have b := cr.comp (f := Prod.snd) (x := (t,z)) continuousAt_snd
      exact (a.add (continuousAt_fst.mul (b.sub a))).prodMk_nhds continuousAt_snd
    have b : l z + t*(r z-l z) ∈ Icc (l z) (r z) :=
      ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
    exact mem_interior_iff_mem_nhds.mpr (c.tendsto.eventually (h _ b))
  obtain ⟨U,V,_,vo,us,vs,m⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  filter_upwards [vo.mem_nhds (vs (mem_singleton _)),cl.eventually_lt cr lt] with x hx hl t ht
  let u := (t-l x)/(r x-l x)
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hl.le),
      (div_le_iff₀ (sub_pos.mpr hl)).mpr (by linarith [ht.2])⟩
  have b : P (L (u,x)) := (interior_subset (s := {p | P (L p)})) (m (show (u,x) ∈ U ×ˢ V from ⟨us hu,hx⟩))
  simpa only [L,u,div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne'),add_sub_cancel] using b

theorem well_integral_smooth {w : ℝ × E → ℝ}
    (cl : ∀ n : ℕ, ContDiffAt ℝ n l z) (cr : ∀ n : ℕ, ContDiffAt ℝ n r z)
    (roots : ∀ᶠ x in 𝓝 z, f (l x,x) = 0 ∧ f (r x,x) = 0 ∧ l x < r x)
    (cf : ∀ t ∈ Icc (l z) (r z), ∀ n : ℕ, ContDiffAt ℝ n f (t,z))
    (cw : ∀ t ∈ Icc (l z) (r z), ∀ n : ℕ, ContDiffAt ℝ n w (t,z))
    (hpos : ∀ t ∈ Ioo (l z) (r z), 0 < f (t,z))
    (left : 0 < deriv (fun t => f (t,z)) (l z))
    (right : deriv (fun t => f (t,z)) (r z) < 0) (n : ℕ) :
    ContDiffAt ℝ n (fun x => ∫ t in l x..r x, w (t,x) * Real.sqrt (f (t,x))) z := by
  obtain ⟨hl,hr,lt⟩ := roots.self_of_nhds
  let g := wellFactor f l r
  have cg (t : ℝ) (ht : t ∈ Icc (l z) (r z)) (j : ℕ) : ContDiffAt ℝ j g (t,z) :=
    wellFactor_smooth (cf t ht) cl cr roots j
  have pos := wellFactor_pos hl hr lt hpos left right (fun t ht => by simpa using cg t ht 1)
  have near : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (l x) (r x),
      ContDiffAt ℝ 1 g (t,x) ∧ ContDiffAt ℝ 1 w (t,x) ∧ 0 < g (t,x) := by
    apply moving_interval (P := fun p => ContDiffAt ℝ 1 g p ∧ ContDiffAt ℝ 1 w p ∧ 0 < g p)
      lt (cl 1).continuousAt (cr 1).continuousAt
    intro t ht
    have a : ContDiffAt ℝ 1 g (t,z) := by simpa using cg t ht 1
    have b : ContDiffAt ℝ 1 w (t,z) := by simpa using cw t ht 1
    exact (a.eventually (by simp)).and ((b.eventually (by simp)).and
      (a.continuousAt.eventually (lt_mem_nhds (pos t ht))))
  apply (phase_smooth lt cl cr cw cg pos n).congr_of_eventuallyEq
  filter_upwards [roots,near] with x hx cx
  have gu : ContinuousOn (fun t => g (t,x)) (Icc (l x) (r x)) :=
    fun t ht => ((cx t ht).1.continuousAt.comp (f := fun u => (u,x))
      (by fun_prop)).continuousWithinAt
  have wu : ContinuousOn (fun t => w (t,x)) (Icc (l x) (r x)) :=
    fun t ht => ((cx t ht).2.1.continuousAt.comp (f := fun u => (u,x))
      (by fun_prop)).continuousWithinAt
  have eq := phase_integral hx.2.2 gu wu (fun t ht => (cx t ht).2.2)
  simp_rw [wellFactor_eq hx.1 hx.2.1 hx.2.2]
  exact eq

end PlasmaLean.Circular
