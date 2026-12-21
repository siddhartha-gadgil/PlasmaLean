/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.SectionFlow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.Clopen

/-! # Field-line trajectories cannot enter an invariant torus -/

public section
namespace PlasmaLean.Contract
open Set Real Filter Topology
open PlasmaLean.Fields PlasmaLean.Forms PlasmaLean.Fields.VacuumBoozer
open PlasmaLean.Design.RationalStellarator (toroidal toroidal_vacuum domain)
open scoped RealInnerProductSpace
variable {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- On a field torus the angular path has nonzero angular speed in physical
time. Inverting its clock gives a physical solution near any chosen time. -/
theorem FieldTorus.local_trajectory (hT : FieldTorus B R z ι)
    (cb : ∀ x ∈ range (torusMap R z), ContinuousAt B x)
    {y : Space} (hy : y ∈ range (torusMap R z)) (s : ℝ) :
    ∃ g : ℝ → Space, g s = y ∧ (∀ t, g t ∈ range (torusMap R z)) ∧
      ∀ᶠ t in 𝓝 s, HasDerivAt g (B (g t)) t := by
  obtain ⟨⟨θ,φ⟩,rfl⟩ := hy
  let path := fun t => cylTorus R z (θ - φ*ι + t*ι) t
  have mem (t) : path t ∈ range (torusMap R z) := ⟨(θ - φ*ι + t*ι,t),rfl⟩
  let w := fun t => ⟪toroidal (path t),B (path t)⟫
  have ne (t) : w t ≠ 0 := hT.toroidalComp_ne_zero _ _
  have dp (t) : HasDerivAt path ((w t)⁻¹ • B (path t)) t := by
    obtain ⟨c,hc⟩ := hT.flow_at (θ-φ*ι) t
    have a := inner_toroidal_of_hasDerivAt hc (hasDerivAt_id t) (hT.R_pos _ _)
    rw [inner_smul_right] at a
    rw [eq_inv_of_mul_eq_one_left a] at hc
    exact hc
  have cw : Continuous (fun t => (w t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht := toroidal_vacuum.contDiffOn.continuousOn.continuousAt
      (toroidal_vacuum.isOpen.mem_nhds (hT.axis_dist_pos (mem t)))
    have c := (dp t).continuousAt
    exact ((ht.comp c).inner ((cb _ (mem t)).comp c)).inv₀ (ne t)
  let F := fun t => s + ∫ x in φ..t, (w x)⁻¹
  have dF (t) : HasStrictDerivAt F (w t)⁻¹ t :=
    (cw.integral_hasStrictDerivAt φ t).const_add s
  have inv := (dF φ).hasStrictFDerivAt_equiv (inv_ne_zero (ne φ))
  let e := inv.toOpenPartialHomeomorph F
  have src : φ ∈ e.source := inv.mem_toOpenPartialHomeomorph_source
  have ef : e φ = s := by change F φ = s; simp [F]
  have tgt : s ∈ e.target := ef ▸ e.map_source src
  refine ⟨path ∘ e.symm,?_,fun t => mem _,?_⟩
  · rw [Function.comp_apply,← ef,e.left_inv src]
    simp only [path,sub_add_cancel]
    rfl
  filter_upwards [e.open_target.mem_nhds tgt] with t ht
  have d := e.hasDerivAt_symm ht (inv_ne_zero (ne _)) (dF (e.symm t)).hasDerivAt
  simpa only [inv_inv,smul_inv_smul₀ (ne _),Function.comp_apply] using (dp (e.symm t)).scomp t d

private theorem same_local {γ g : ℝ → Space} {a b s : ℝ}
    (d : ∀ t ∈ Icc a b, HasDerivAt γ (B (γ t)) t)
    (hs : s ∈ Icc a b) (eq : g s = γ s) (dg : ∀ᶠ t in 𝓝 s, HasDerivAt g (B (g t)) t)
    (cb : ContDiffAt ℝ 1 B (γ s)) :
    ∀ᶠ t in 𝓝[Icc a b] s, γ t = g t := by
  obtain ⟨K,U,hu,lip⟩ := cb.exists_lipschitzOnWith
  have ng : U ∈ 𝓝 (g s) := by rw [eq]; exact hu
  have good := dg.and (((d s hs).continuousAt.eventually hu).and
    (dg.self_of_nhds.continuousAt.eventually ng))
  obtain ⟨l,r,m,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds m),self_mem_nhdsWithin]
    with t ht h
  rcases le_total s t with st | ts
  · have i : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 h.2
    have j : Icc s t ⊆ Ioo l r := fun y hy => ⟨m.1.trans_le hy.1,hy.2.trans_lt ht.2⟩
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => B) (s := fun _ => U)
      (K := K) (fun _ _ => lip) _ _ _ _ _ _ eq.symm (right_mem_Icc.mpr st)
    · exact fun y hy => (d y (i hy)).continuousAt.continuousWithinAt
    · exact fun y hy => (d y (i (Ico_subset_Icc_self hy))).hasDerivWithinAt
    · exact fun y hy => (sub (j (Ico_subset_Icc_self hy))).2.1
    · exact fun y hy => (sub (j hy)).1.continuousAt.continuousWithinAt
    · exact fun y hy => (sub (j (Ico_subset_Icc_self hy))).1.hasDerivWithinAt
    · exact fun y hy => (sub (j (Ico_subset_Icc_self hy))).2.2
  · have i : Icc t s ⊆ Icc a b := Icc_subset_Icc h.1 hs.2
    have j : Icc t s ⊆ Ioo l r := fun y hy => ⟨ht.1.trans_le hy.1,hy.2.trans_lt m.2⟩
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => B) (s := fun _ => U)
      (K := K) (fun _ _ => lip) _ _ _ _ _ _ eq.symm (left_mem_Icc.mpr ts)
    · exact fun y hy => (d y (i hy)).continuousAt.continuousWithinAt
    · exact fun y hy => (d y (i (Ioc_subset_Icc_self hy))).hasDerivWithinAt
    · exact fun y hy => (sub (j (Ioc_subset_Icc_self hy))).2.1
    · exact fun y hy => (sub (j hy)).1.continuousAt.continuousWithinAt
    · exact fun y hy => (sub (j (Ioc_subset_Icc_self hy))).1.hasDerivWithinAt
    · exact fun y hy => (sub (j (Ioc_subset_Icc_self hy))).2.2

/-- Membership in a field torus is constant along a field line on a closed
time interval. The regularity assumption is local to the torus. -/
theorem FieldTorus.mem_iff_of_trajectory (hT : FieldTorus B R z ι)
    (cb : ∀ x ∈ range (torusMap R z), ContDiffAt ℝ 1 B x)
    {γ : ℝ → Space} {a b s t : ℝ} (d : ∀ u ∈ Icc a b, HasDerivAt γ (B (γ u)) u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    γ s ∈ range (torusMap R z) ↔ γ t ∈ range (torusMap R z) := by
  let K := range (torusMap R z)
  refine isPreconnected_Icc.induction₂' (fun x y => γ x ∈ K ↔ γ y ∈ K)
    ?_ (fun _ _ _ _ _ _ h k => h.trans k) hs ht
  intro x hx
  by_cases h : γ x ∈ K
  · obtain ⟨g,eq,mem,dg⟩ := hT.local_trajectory (fun y hy => (cb y hy).continuousAt) h x
    filter_upwards [same_local d hx eq dg (cb _ h)] with y hy
    have m : γ y ∈ K := hy.symm ▸ mem y
    exact ⟨iff_of_true h m,iff_of_true m h⟩
  · have op : IsOpen Kᶜ := hT.isCompact_range_torusMap.isClosed.isOpen_compl
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((d x hx).continuousAt.preimage_mem_nhds (op.mem_nhds h))] with y hy
    exact ⟨iff_of_false h hy,iff_of_false hy h⟩

theorem FieldTorus.no_crossing (hT : FieldTorus B R z ι)
    {U : Set Space} (op : IsOpen U) (sub : range (torusMap R z) ⊆ U)
    (cb : ContDiffOn ℝ 1 B U) {γ : ℝ → Space} {a b : ℝ}
    (zero : 0 ∈ Icc a b) (d : ∀ t ∈ Icc a b, HasDerivAt γ (B (γ t)) t)
    (off : γ 0 ∉ range (torusMap R z)) : ∀ t ∈ Icc a b, γ t ∉ range (torusMap R z) :=
  fun _ ht => mt (hT.mem_iff_of_trajectory
    (fun _ hy => cb.contDiffAt (op.mem_nhds (sub hy))) d ht zero).mp off

end PlasmaLean.Contract
