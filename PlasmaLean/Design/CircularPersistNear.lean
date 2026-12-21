/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTube
public import PlasmaLean.Design.CircularPersistSpeed

/-! # Uniform persistence of shifted velocities in a tube around a seed orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open Metric Vacuum

def shifted (B₀ B : Space → Space) (y : ℝ → Plane) (t : ℝ) (x : Plane) :=
  speedOf B t (y t + x) - speedOf B₀ t (y t)

theorem shifted_deriv (B₀ B : Space → Space) (y : ℝ → Plane) (t : ℝ) (x : Plane) :
    fderiv ℝ (shifted B₀ B y t) x = fderiv ℝ (speedOf B t) (y t + x) := by
  unfold shifted
  rw [fderiv_sub_const,fderiv_comp_add_left]

variable {ι : Type*} {l : Filter ι} {B : ι → Space → Space} {B₀ : Space → Space}
  {U V : Set Space} {y : ℝ → Plane} {T : ℝ}

private theorem field_smooth {F : Space → Space} (v : VacuumField U F)
    {z : Space} (hz : z ∈ U) : ContDiffAt ℝ 1 F z :=
  (v.contDiffOn.contDiffAt (v.isOpen.mem_nhds hz)).of_le (by norm_num)

private theorem close_speed {α : Type*} {a : Filter α} {j : α → ι} {p : α → ℝ × Plane}
    {p₀ : ℝ × Plane} (v₀ : VacuumField U B₀) (ov : IsOpen V) (mu : point p₀ ∈ U)
    (mv : point p₀ ∈ V) (pos : 0 < angular p₀.1 (B₀ (point p₀)))
    (vac : ∀ᶠ i in l, VacuumField V (B i)) (val : TendstoUniformlyOn B B₀ l V)
    (der : TendstoUniformlyOn (fun i => fderiv ℝ (B i)) (fderiv ℝ B₀) l V)
    (hj : Tendsto j a l) (hp : Tendsto p a (𝓝 p₀)) :
    (∀ᶠ i in a, point (p i) ∈ V ∧ 0 < angular (p i).1 (B (j i) (point (p i)))) ∧
    Tendsto (fun i => speedOf (B (j i)) (p i).1 (p i).2) a (𝓝 (speedOf B₀ p₀.1 p₀.2)) ∧
    Tendsto (fun i => fderiv ℝ (speedOf (B (j i)) (p i).1) (p i).2) a
      (𝓝 (fderiv ℝ (speedOf B₀ p₀.1) p₀.2)) := by
  have t := point_smooth.continuous.continuousAt.tendsto.comp hp
  have m := t.eventually (ov.eventually_mem mv)
  have tv := tendsto_nhdsWithin_iff.mpr (And.intro t m)
  have vv : TendstoUniformlyOn (fun i => B (j i)) B₀ a V := fun u hu => hj.eventually (val u hu)
  have dd : TendstoUniformlyOn (fun i => fderiv ℝ (B (j i))) (fderiv ℝ B₀) a V :=
    fun u hu => hj.eventually (der u hu)
  have d₀ := field_smooth v₀ mu
  have di : ∀ᶠ i in a, DifferentiableAt ℝ (B (j i)) (point (p i)) := by
    filter_upwards [hj.eventually vac,m] with i hi mi
    exact hi.differentiableAt mi
  obtain ⟨ok,rest⟩ := speed_tendsto hp di (v₀.differentiableAt mu)
    (vv.tendsto_comp d₀.continuousAt.continuousWithinAt tv)
    (dd.tendsto_comp (d₀.continuousAt_fderiv one_ne_zero).continuousWithinAt tv) pos
  exact ⟨m.and ok,rest⟩

theorem near_speed (sy : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 y t) (v₀ : VacuumField U B₀)
    (ov : IsOpen V) (mu : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ U)
    (mv : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ V)
    (pos : ∀ t ∈ Icc (-T) T, 0 < angular t (B₀ (point (t,y t))))
    (vac : ∀ᶠ i in l, VacuumField V (B i)) (val : TendstoUniformlyOn B B₀ l V)
    (der : TendstoUniformlyOn (fun i => fderiv ℝ (B i)) (fderiv ℝ B₀) l V) :
    NearZero (fun i => shifted B₀ (B i) y) l T (fun t => fderiv ℝ (speedOf B₀ t) (y t)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:Plane) r,
      point (t,y t+x) ∈ V ∧ 0 < angular t (B i (point (t,y t+x))) := by
  let S := Icc (-T) T
  let L := fun t => l ×ˢ (𝓝[S] t ×ˢ 𝓝 (0:Plane))
  let Z := ι × ℝ × Plane
  let p := fun z : ι × ℝ × Plane => (z.2.1,y z.2.1 + z.2.2)
  have ti (t) : Tendsto (fun z : Z => z.1) (L t) l := tendsto_fst
  have tt (t) : Tendsto (fun z : Z => z.2.1) (L t) (𝓝[S] t) := tendsto_fst.comp tendsto_snd
  have ct (t) : Tendsto (fun z : Z => z.2.1) (L t) (𝓝 t) :=
    (tt t).mono_right nhdsWithin_le_nhds
  have tp (t) (ht : t ∈ S) : Tendsto p (L t) (𝓝 (t,y t)) := by
    have tx : Tendsto (fun z : Z => z.2.2) (L t) (𝓝 (0:Plane)) := tendsto_snd.comp tendsto_snd
    have m := (ct t).prodMk_nhds ((((sy t ht).continuousAt.tendsto.comp (ct t))).add tx)
    rwa [add_zero] at m
  have close (t) (ht : t ∈ S) := close_speed (p₀ := (t,y t)) v₀ ov (mu t ht) (mv t ht)
    (pos t ht) vac val der (ti t) (tp t ht)
  have smooth (t) (ht : t ∈ S) : ContDiffAt ℝ 1 (Function.uncurry (speedOf B₀)) (t,y t) :=
    speed_smooth (field_smooth v₀ (mu t ht)) (pos t ht)
  have cont : ContinuousOn (fun t => fderiv ℝ (speedOf B₀ t) (y t)) S := by
    intro t ht
    have ty : Tendsto (fun u => (u,y u)) (𝓝[S] t) (𝓝 (t,y t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk_nhds (sy t ht).continuousAt)
    have tv := point_smooth.continuous.continuousAt.tendsto.comp ty
    have d := field_smooth v₀ (mu t ht)
    exact (speed_tendsto (B := fun _ => B₀) ty
      ((tv.eventually (v₀.isOpen.eventually_mem (mu t ht))).mono fun _ h => v₀.differentiableAt h)
      (v₀.differentiableAt (mu t ht)) (d.continuousAt.tendsto.comp tv)
      ((d.continuousAt_fderiv one_ne_zero).tendsto.comp tv) (pos t ht)).2.2
  refine ⟨⟨cont,?_⟩,tube isCompact_Icc (fun t ht => (close t ht).1)⟩
  intro ε pe
  apply tube isCompact_Icc
  intro t ht
  obtain ⟨good,v,d⟩ := close t ht
  have ts : Tendsto (fun z : Z => speedOf B₀ z.2.1 (y z.2.1)) (L t)
      (𝓝 (speedOf B₀ t (y t))) := (smooth t ht).continuousAt.tendsto.comp
    ((ct t).prodMk_nhds ((sy t ht).continuousAt.tendsto.comp (ct t)))
  have small := (v.sub ts).norm
  have near := ((cont t ht).tendsto.comp (tt t)).dist d
  rw [sub_self,norm_zero] at small
  rw [dist_self] at near
  have ins : ∀ᶠ z : Z in L t, z.2.1 ∈ S := (tt t).eventually self_mem_nhdsWithin
  filter_upwards [good,(ti t).eventually vac,ins,small.eventually (gt_mem_nhds pe),
    near.eventually (gt_mem_nhds pe)] with z ok vi ht' small' near'
  refine ⟨?_,small',by rw [shifted_deriv]; exact near'⟩
  have sm := speed_smooth (p := p z) (field_smooth vi ok.1) ok.2
  have cy : ContDiffAt ℝ 1 (fun w : ℝ × Plane => y w.1) z.2 :=
    (sy _ ht').comp _ contDiffAt_fst
  exact (sm.comp z.2 (f := fun w : ℝ × Plane => (w.1,y w.1+w.2))
    (contDiffAt_fst.prodMk (cy.add contDiffAt_snd))).sub
    ((smooth _ ht').comp z.2 (f := fun w : ℝ × Plane => (w.1,y w.1))
      (contDiffAt_fst.prodMk cy))

end PlasmaLean.Circular.Construction.Flow.Persist
