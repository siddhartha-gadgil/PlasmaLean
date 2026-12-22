/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumPair

/-! # Uniform separation of nearby parallel surfaces modulo angular periods -/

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

def angularCell : Set Plane := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

theorem uniform_separation {F : BoxPoint → Space} (c : Continuous F)
    (loc : ∀ q : Plane, ∃ U ∈ 𝓝 ((0:ℝ),q), InjOn F U)
    (shift : ∀ q p : Plane, F (0,q) = F (0,p) →
      ∃ d : Plane, q+d=p ∧ ∀ t z, F (t,z+d) = F (t,z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ, |r| < δ → |s| < δ →
      ∀ q ∈ angularCell, ∀ p ∈ angularCell, F (r,q) = F (s,p) →
        r = s ∧ F (0,q) = F (0,p) := by
  let E := {z : Plane × Plane × Plane |
    F (z.1.1,z.2.1) = F (z.1.2,z.2.2) →
      z.1.1 = z.1.2 ∧ F (0,z.2.1) = F (0,z.2.2)}
  have n : ({0} : Set Plane) ×ˢ (angularCell ×ˢ angularCell) ⊆ interior E := by
    rintro ⟨u,q,p⟩ ⟨hu,_⟩
    change u = 0 at hu
    subst u
    rw [mem_interior_iff_mem_nhds]
    let a : Plane × Plane × Plane → BoxPoint := fun z => (z.1.1,z.2.1)
    let b : Plane × Plane × Plane → BoxPoint := fun z => (z.1.2,z.2.2)
    have ca : Continuous a := by unfold a; fun_prop
    have cb : Continuous b := by unfold b; fun_prop
    by_cases h : F (0,q) = F (0,p)
    · obtain ⟨d,rfl,per⟩ := shift q p h
      obtain ⟨U,hu,inj⟩ := loc (q+d)
      let k : Plane × Plane × Plane → BoxPoint := fun z => (z.1.1,z.2.1+d)
      have ck : Continuous k := by unfold k; fun_prop
      apply Filter.mem_of_superset (inter_mem (ck.continuousAt.preimage_mem_nhds hu)
        (cb.continuousAt.preimage_mem_nhds hu))
      rintro ⟨⟨r,s⟩,x,y⟩ ⟨hx,hy⟩ (e : F (r,x) = F (s,y))
      have eq : (r,x+d) = (s,y) := inj hx hy ((per r x).trans e)
      exact ⟨congrArg Prod.fst eq,by rw [← show x+d = y from congrArg Prod.snd eq,per]⟩
    · have ne : ∀ᶠ z in 𝓝 ((0:Plane),q,p), F (a z) ≠ F (b z) :=
        (isOpen_ne_fun (c.comp ca) (c.comp cb)).eventually_mem h
      exact ne.mono fun _ hn e => (hn e).elim
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ := generalized_tube_lemma isCompact_singleton
    (cp.prod cp) isOpen_interior n
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  refine ⟨δ,pδ,?_⟩
  intro r s hr hs q hq p hp
  have h : (r,s) ∈ u := sub (by simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using (max_lt hr hs))
  exact show ((r,s),q,p) ∈ E from interior_subset (inc ⟨h,hv ⟨hq,hp⟩⟩)

end Persist

end PlasmaLean.Circular.Construction.Flow
