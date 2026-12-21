/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEnergyFactor
public import PlasmaLean.Theory.Circular.BouncePhase

/-! # Smooth data for bounce phase coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p π) {θ : ℝ}

/-- The same moving mirror pair and divided energy gap are used throughout
the orbit and the integral over phase. -/
structure PhaseData (θ : ℝ) where
  l : ℝ × Plane → ℝ
  r : ℝ × Plane → ℝ
  G : ℝ × ℝ × Plane → ℝ
  left : l (2-cos θ,0) = -θ
  right : r (2-cos θ,0) = θ
  cl : ∀ n : ℕ, ContDiffAt ℝ n l (2-cos θ,0)
  cr : ∀ n : ℕ, ContDiffAt ℝ n r (2-cos θ,0)
  cg : ∀ t ∈ Icc (-θ) θ, ∀ n : ℕ, ContDiffAt ℝ n G (t,2-cos θ,0)
  cw : ∀ t ∈ Icc (-θ) θ, ∀ n : ℕ,
    ContDiffAt ℝ n (fun y : ℝ × ℝ × Plane => g.flightWeight y.2 y.1) (t,2-cos θ,0)
  near : ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)),
      -π < l x ∧ l x < 0 ∧ 0 < r x ∧ r x < π ∧
      (∀ t, g.energyGap (t,x) = (t-l x)*(r x-t)*G (t,x)) ∧
      (∀ t ∈ Icc (l x) (r x), DifferentiableAt ℝ (fun u => G (u,x)) t) ∧
      (∀ t ∈ Icc (l x) (r x), 0 < G (t,x)) ∧
      ContinuousOn (g.flightWeight x) (Icc (l x) (r x)) ∧
      (∀ t ∈ Icc (l x) (r x), 0 < g.flightWeight x t) ∧
      ∀ t ∈ Icc (-π) π, 0 < g.energyGap (t,x) ↔ t ∈ Ioo (l x) (r x)

theorem phase_data (hh : IsHarmonic p) (hp : Seed.Fits p) (ht : θ ∈ Ioo 0 π) :
    Nonempty (PhaseData g θ) := by
  let z : ℝ × Plane := (2-cos θ,0)
  obtain ⟨l,r,el,er,cl,cr,h⟩ := g.energy_mirrors hh hp ht
  let w := fun x : ℝ × (ℝ × Plane) => g.length x.2.2.1 x.2.2.2 1 x.1
  have roots : ∀ᶠ x in 𝓝 z,
      g.energyGap (l x,x) = 0 ∧ g.energyGap (r x,x) = 0 ∧ l x < r x :=
    h.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1.trans hx.2.2.2.1⟩
  have inside {t : ℝ} (hm : t ∈ Icc (l z) (r z)) : t ∈ Ioo (-π) π := by
    change l z = -θ at el
    change r z = θ at er
    exact ⟨by linarith [ht.2,hm.1],by linarith [ht.2,hm.2]⟩
  have cf := fun t h => g.energyGap_smooth hh hp z.1 (inside (t := t) h)
  have cw (t : ℝ) (hm : t ∈ Icc (l z) (r z)) (j : ℕ) : ContDiffAt ℝ j w (t,z) :=
    (g.length_smooth hh hp (inside hm) j).comp
      (f := fun x : ℝ × (ℝ × Plane) => (x.1,x.2.2)) (t,z) (by fun_prop)
  have pos (t : ℝ) (hm : t ∈ Ioo (l z) (r z)) : 0 < g.energyGap (t,z) :=
    (h.self_of_nhds.2.2.2.2.1 t (Ioo_subset_Icc_self (inside (Ioo_subset_Icc_self hm)))).mpr hm
  have d (t : ℝ) (hm : t ∈ Ioo (-π) π) :
      deriv (fun x => g.energyGap (x,z)) t = -sin t := by
    have a := ((g.energyGap_smooth hh hp z.1 hm 1).differentiableAt (by simp)).hasFDerivAt
    exact (a.comp_hasDerivAt (f := fun x : ℝ => (x,z)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv.trans
        (g.energyGap_derivative hh hp θ hm)
  have b := roots.self_of_nhds.2.2.le
  have sn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have left : 0 < deriv (fun x => g.energyGap (x,z)) (l z) := by
    rw [d _ (inside (left_mem_Icc.mpr b)),el,sin_neg,neg_neg]
    exact sn
  have right : deriv (fun x => g.energyGap (x,z)) (r z) < 0 := by
    rw [d _ (inside (right_mem_Icc.mpr b)),er]
    exact neg_neg_of_pos sn
  let G := wellFactor g.energyGap l r
  have cg (t : ℝ) (ht : t ∈ Icc (l z) (r z)) : ContDiffAt ℝ 1 G (t,z) := by
    simpa using wellFactor_smooth (cf t ht) cl cr roots 1
  obtain ⟨hl,hr,lt⟩ := roots.self_of_nhds
  have pg := wellFactor_pos hl hr lt pos left right cg
  have near : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (l x) (r x),
      ContDiffAt ℝ 1 G (t,x) ∧ ContDiffAt ℝ 1 w (t,x) ∧ 0 < G (t,x) ∧ 0 < w (t,x) := by
    apply moving_interval (P := fun y => ContDiffAt ℝ 1 G y ∧ ContDiffAt ℝ 1 w y ∧
      0 < G y ∧ 0 < w y) lt (cl 1).continuousAt (cr 1).continuousAt
    intro t ht
    have a := cg t ht
    have c : ContDiffAt ℝ 1 w (t,z) := by simpa using cw t ht 1
    have pw : 0 < w (t,z) := by
      have axis := (g.base hp 0 0 t (Ioo_subset_Icc_self (inside ht))).2
      simp only [length,ray,Prod.mk_zero_zero,smul_zero] at axis
      simp [w,z,length,ray,axis]
    exact (a.eventually (by simp)).and ((c.eventually (by simp)).and
      ((a.continuousAt.eventually (lt_mem_nhds (pg t ht))).and
        (c.continuousAt.eventually (lt_mem_nhds pw))))
  refine ⟨l,r,G,el,er,cl,cr,?_,?_,?_⟩
  · intro t htm n
    apply wellFactor_smooth _ cl cr roots n
    exact cf t (by rw [el,er]; exact htm)
  · intro t htm n
    exact cw t (by rw [el,er]; exact htm) n
  filter_upwards [h,near] with x hx cx
  obtain ⟨zl,zr,lo,hi,gap,ll,rr⟩ := hx
  refine ⟨ll,lo,hi,rr,wellFactor_eq zl zr (lo.trans hi),
    ?_,fun t ht => (cx t ht).2.2.1,?_,fun t ht => (cx t ht).2.2.2,gap⟩
  · intro t ht
    exact ((cx t ht).1.comp t (f := fun u : ℝ => (u,x)) (by fun_prop)).differentiableAt one_ne_zero
  · intro t ht
    exact ((cx t ht).2.1.continuousAt.comp (f := fun u => (u,x)) (by fun_prop)).continuousWithinAt

end PlasmaLean.Circular.Construction.Flow
