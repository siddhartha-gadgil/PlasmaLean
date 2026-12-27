/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceBalance
public import PlasmaLean.Design.CircularConfiningCore

/-! # Global confinement in the realized open plasma core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData Forms Contract
open scoped Classical

namespace TraceVacuum

variable {B : Space → Space} {R z : ℝ → ℝ → ℝ}

/-- Lift a tangent vector field locally by projecting the immersion onto its
tangent plane at the initial point. No nonvanishing or rotation law is needed. -/
theorem boundary_solution (emb : EmbeddedTorus R z)
    (cb : ∀ x ∈ range (torusMap R z), ContDiffAt ℝ 1 B x)
    (tan : ∀ q, ∃ w, fderiv ℝ (torusMap R z) q w = B (torusMap R z q))
    {y : Space} (hy : y ∈ range (torusMap R z)) (s : ℝ) :
    ∃ g : ℝ → Space, g s = y ∧ (∀ t, g t ∈ range (torusMap R z)) ∧
      ∀ᶠ t in 𝓝 s, HasDerivAt g (B (g t)) t := by
  obtain ⟨q,rfl⟩ := hy
  let J := torusMap R z
  have cJ : ContDiff ℝ 2 J := emb.toPeriodicC2Torus.contDiff_torusMap
  obtain ⟨p,hp⟩ := (fderiv ℝ J q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (emb.immersion q))
  let P := p.toContinuousLinearMap
  let L := fun x => P.comp (fderiv ℝ J x)
  have cL : ContDiff ℝ 1 L := contDiff_const.clm_comp (cJ.fderiv_right (by norm_num))
  let U := {x | (L x).IsInvertible}
  have op : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage cL.continuous
  have mem : q ∈ U := by
    have eq : L q = ContinuousLinearMap.id ℝ AnglePoint := by
      apply ContinuousLinearMap.ext
      intro x
      exact DFunLike.congr_fun hp x
    change (L q).IsInvertible
    rw [eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ AnglePoint,rfl⟩
  let V := fun x => (L x).inverse (P (B (J x)))
  have reg : ContDiffOn ℝ 1 V U := by
    intro x hx
    have inv : (L x).IsInvertible := hx
    have cf := (cb _ (mem_range_self (f := J) x)).comp x
      (cJ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    exact (((inv.contDiffAt_map_inverse (n := 1)).comp x cL.contDiffAt).clm_apply
      (P.contDiff.contDiffAt.comp x cf)).contDiffWithinAt
  have lift (x) (hx : x ∈ U) : fderiv ℝ J x (V x) = B (J x) := by
    obtain ⟨w,hw⟩ := tan x
    have inv : (L x).IsInvertible := hx
    change fderiv ℝ J x ((L x).inverse (P (B (torusMap R z x)))) = B (torusMap R z x)
    rw [← hw]
    change fderiv ℝ J x ((L x).inverse (L x w)) = fderiv ℝ J x w
    rw [inv.inverse_apply_self]
  obtain ⟨ε,he,loc⟩ := ODEGlobal.uniform_local_existence op reg
    (isCompact_singleton (x := q)) (singleton_subset_iff.mpr mem)
  obtain ⟨β,eq,d⟩ := loc q (mem_singleton _) s
  have m : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith,by linarith⟩
  have near : ∀ᶠ t in 𝓝 s, β t ∈ U :=
    (d s m).continuousAt.preimage_mem_nhds (op.mem_nhds (eq.symm ▸ mem))
  refine ⟨J ∘ β,congrArg J eq,fun t => mem_range_self _,?_⟩
  filter_upwards [near,isOpen_Ioo.mem_nhds m] with t ht tm
  simpa only [Function.comp_apply,lift _ ht] using
    ((cJ.differentiable (by norm_num) (β t)).hasFDerivAt.comp_hasDerivAt t (d t tm))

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
theorem boundary_iff (emb : EmbeddedTorus R z)
    (tan : ∀ q, ∃ w, fderiv ℝ (torusMap R z) q w = B (torusMap R z q))
    (cb : ∀ x ∈ range (torusMap R z), ContDiffAt ℝ 1 B x)
    {γ : ℝ → Space} {a b s t : ℝ} (d : ∀ u ∈ Icc a b, HasDerivAt γ (B (γ u)) u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    γ s ∈ range (torusMap R z) ↔ γ t ∈ range (torusMap R z) := by
  let K := range (torusMap R z)
  refine isPreconnected_Icc.induction₂' (fun x y => γ x ∈ K ↔ γ y ∈ K)
    ?_ (fun _ _ _ _ _ _ h k => h.trans k) hs ht
  intro x hx
  by_cases h : γ x ∈ K
  · obtain ⟨g,eq,mem,dg⟩ := boundary_solution emb cb tan h x
    filter_upwards [same_local d hx eq dg (cb _ h)] with y hy
    have m : γ y ∈ K := hy.symm ▸ mem y
    exact ⟨iff_of_true h m,iff_of_true m h⟩
  · have op : IsOpen Kᶜ := emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((d x hx).continuousAt.preimage_mem_nhds (op.mem_nhds h))] with y hy
    exact ⟨iff_of_false h hy,iff_of_false hy h⟩

variable {K : Set Space} {n : ℕ} {l : ℝ} {j : Jet K n} {a b d e : AnglePoint → Space}
    (v : TraceVacuum l j a b d e)

/-- Every local classical trajectory of the interior representative remains
in the same path component of the complement of the inner interface. -/
theorem core_invariant : ODEGlobal.LocallyInvariant v.F (core v.R v.z) := by
  intro u w γ hu hw start dg t ht
  have zero : 0 ∈ Icc u w := ⟨hu,hw⟩
  have off (s) (hs : s ∈ Icc u w) : γ s ∉ range (torusMap v.R v.z) :=
    mt (boundary_iff v.dom.inner (B := v.F)
      (fun q => by rw [v.trace₁]; exact v.tangent₁ q)
      (fun _ hy => v.coreVac.contDiffOn.contDiffAt
        (v.coreVac.isOpen.mem_nhds (v.dom.inside hy).1)) dg hs zero).mp
      (pathComponentIn_subset start)
  have join := ((convex_Icc u w).isPathConnected ⟨0,zero⟩).joinedIn _ zero _ ht
  have c : ContinuousOn γ (Icc u w) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  exact JoinedIn.trans start ((join.map c).mono (image_subset_iff.mpr fun _ hx => off _ hx))

/-- A unique two-sided field line for the interior representative. -/
theorem core_flow {x : Space} (hx : x ∈ core v.R v.z) :
    (∃! γ : ℝ → Space, γ 0 = x ∧ IsFieldLine v.F γ) ∧
      ∀ γ, γ 0 = x → IsFieldLine v.F γ → ∀ t, γ t ∈ core v.R v.z :=
  ODEGlobal.existsUnique_global v.coreVac.isOpen v.coreVac.contDiffOn v.dom.ci
    v.dom.first subset_closure v.core_invariant hx

variable (H : Space → Space)

private theorem field_agrees {x : Space} (hx : x ∈ core v.R v.z) :
    v.field H =ᶠ[𝓝 x] v.F := by
  filter_upwards [v.dom.oi.mem_nhds hx] with y hy
  exact piecewise_eq_of_mem _ _ _ hy

private theorem to_realized {γ : ℝ → Space} (h : γ 0 ∈ core v.R v.z)
    (dγ : IsFieldLine v.F γ) : IsFieldLine (v.field H) γ := by
  intro t
  rw [(v.field_agrees H ((v.core_flow h).2 γ rfl dγ t)).self_of_nhds]
  exact dγ t

/-- Even an arbitrary exterior continuation cannot affect a local
classical trajectory of the piecewise field that starts in the open core. -/
theorem realized_invariant : ODEGlobal.LocallyInvariant (v.field H) (core v.R v.z) := by
  intro u w γ hu hw start dg t ht
  have zero : 0 ∈ Icc u w := ⟨hu,hw⟩
  obtain ⟨⟨g,⟨eq,fg⟩,_⟩,stay⟩ := v.core_flow start
  have mem := stay g eq fg
  have pg := v.to_realized H (mem 0) fg
  have same : γ 0 = g 0 ↔ γ t = g t := by
    refine isPreconnected_Icc.induction₂' (fun x y => γ x = g x ↔ γ y = g y)
      ?_ (fun _ _ _ _ _ _ h k => h.trans k) zero ht
    intro s hs
    by_cases h : γ s = g s
    · have cs : ContDiffAt ℝ 1 (v.field H) (γ s) := by
        rw [h]
        exact (v.coreVac.contDiffOn.contDiffAt
          (v.coreVac.isOpen.mem_nhds (v.dom.first (subset_closure (mem s))))).congr_of_eventuallyEq
            (v.field_agrees H (mem s))
      filter_upwards [same_local dg hs h.symm (Eventually.of_forall pg) cs] with r hr
      exact ⟨iff_of_true h hr,iff_of_true hr h⟩
    · have ne : ∀ᶠ r in 𝓝 s, γ r ≠ g r :=
        ((dg s hs).continuousAt.prodMk_nhds (pg s).continuousAt).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ne] with r hr
      exact ⟨iff_of_false h hr,iff_of_false hr h⟩
  rw [same.mp eq.symm]
  exact mem t

/-- Global existence, uniqueness and confinement for the piecewise
equilibrium field from any point of the open plasma core. -/
theorem realized_flow {x : Space} (hx : x ∈ core v.R v.z) :
    (∃! γ : ℝ → Space, γ 0 = x ∧ IsFieldLine (v.field H) γ) ∧
      ∀ γ, γ 0 = x → IsFieldLine (v.field H) γ → ∀ t, γ t ∈ core v.R v.z := by
  obtain ⟨⟨g,⟨eq,fg⟩,uniq⟩,stay⟩ := v.core_flow hx
  have mem (γ) (h : γ 0 = x) (dg : IsFieldLine (v.field H) γ) :=
    ODEGlobal.global_mem (v.realized_invariant H) dg (h ▸ hx)
  refine ⟨⟨g,⟨eq,v.to_realized H (stay g eq fg 0) fg⟩,?_⟩,mem⟩
  rintro γ ⟨h,dg⟩
  apply uniq
  refine ⟨h,fun t => ?_⟩
  rw [← (v.field_agrees H (mem γ h dg t)).self_of_nhds]
  exact dg t

end TraceVacuum
end PlasmaLean.Circular.Construction.Flow.Persist
