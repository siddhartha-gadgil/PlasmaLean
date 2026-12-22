/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRunsLocal

/-! # A compact common tube for nearby launch trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric
open Travel

theorem RunsIn.mono {K L : Set Input} {U : Set Space} {V : Space → Space} {q : Input}
    (h : RunsIn K U V q) (sub : K ⊆ L) : RunsIn L U V q :=
  ⟨h.1,h.2.1,fun t ht => sub (h.2.2 t ht)⟩

theorem section_runs {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {δ : ℝ} (pd : 0 < δ) :
    let S := range (torusMap R z)
    ∃ (K : Set Input) (ρ ε : ℝ), IsCompact K ∧ 0 < ρ ∧ 0 < ε ∧
      MapsTo point K (thickening (δ/2) S) ∧
      (∀ q ∈ K, 0 < angular q.1 (target p (point q))) ∧
      ∀ V, VacuumField (thickening δ S) V →
        (∀ y ∈ thickening δ S, ‖V y - target p y‖ ≤ ε ∧
          ‖fderiv ℝ V y - fderiv ℝ (target p) y‖ ≤ ε) →
        ∀ q : Input, |q.1| ≤ 2*π → q.2 ∈ cthickening ρ (range d.Z) →
          RunsIn K (thickening δ S) V q := by
  intro S
  let U := thickening δ S
  let O := thickening (δ/2) S
  have run : ∃ (K : Set Input) (D : Set Plane), IsCompact K ∧ MapsTo point K O ∧
      (∀ q ∈ K, 0 < angular q.1 (target p (point q))) ∧ IsOpen D ∧ range d.Z ⊆ D ∧
      ∀ᶠ V in fields (target p) U, ∀ q : Input, |q.1| ≤ 2*π → q.2 ∈ D → RunsIn K U V q := by
    apply (curve_compact d).induction_on (p := fun A =>
      ∃ (K : Set Input) (D : Set Plane), IsCompact K ∧ MapsTo point K O ∧
        (∀ q ∈ K, 0 < angular q.1 (target p (point q))) ∧ IsOpen D ∧ A ⊆ D ∧
        ∀ᶠ V in fields (target p) U, ∀ q : Input, |q.1| ≤ 2*π → q.2 ∈ D → RunsIn K U V q)
    · exact ⟨∅,∅,isCompact_empty,fun _ h => h.elim,fun _ h => h.elim,isOpen_empty,
        Subset.rfl,Eventually.of_forall fun _ _ _ h => h.elim⟩
    · rintro _ _ sub ⟨K,D,cp,inc,pos,op,le,ev⟩
      exact ⟨K,D,cp,inc,pos,op,sub.trans le,ev⟩
    · rintro _ _ ⟨K,D,cp,inc,pos,op,le,ev⟩ ⟨L,E,cl,inl,pl,oe,me,el⟩
      refine ⟨K ∪ L,D ∪ E,cp.union cl,fun _ h => h.elim (fun m => inc m) (fun m => inl m),
        fun q h => h.elim (pos q) (pl q),op.union oe,union_subset_union le me,?_⟩
      filter_upwards [ev,el] with V i j q ht hq
      exact hq.elim (fun m => (i q ht m).mono subset_union_left)
        (fun m => (j q ht m).mono subset_union_right)
    · rintro _ ⟨x,rfl⟩
      have o := orbit d h inside x
      obtain ⟨K,D,cp,inc,pos,op,m,ev⟩ := runs_local (V := U) (S := O)
        (seed_path F (inside x)) vac isOpen_thickening isOpen_thickening
        (fun t ht => h.in_domain (o t ht).1)
        (fun t ht => self_subset_thickening pd S (o t ht).1)
        (fun t ht => self_subset_thickening (half_pos pd) S (o t ht).1)
        (fun t ht => (o t ht).2)
      exact ⟨D,mem_nhdsWithin_of_mem_nhds (op.mem_nhds m),K,D,cp,inc,pos,op,Subset.rfl,ev⟩
  obtain ⟨K,D,cp,inc,pos,op,sub,ev⟩ := run
  obtain ⟨ρ,pr,small⟩ := (curve_compact d).exists_cthickening_subset_open op sub
  obtain ⟨ε,pe,val⟩ := fields_mem ev
  refine ⟨K,ρ,ε/2,cp,pr,half_pos pe,inc,pos,?_⟩
  intro V vv bd q ht hq
  refine val V vv ?_ q ht (small hq)
  intro y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact ⟨(bd y hy).1.trans_lt (half_lt_self pe),(bd y hy).2.trans_lt (half_lt_self pe)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
