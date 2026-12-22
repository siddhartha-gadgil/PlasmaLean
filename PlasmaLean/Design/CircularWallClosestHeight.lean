/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLocalHeight

/-! # An invariant closest-root selector for a moving interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric CircleEquation

open scoped ComplexConjugate

open MeasureTheory


namespace CurvedFace

def closestRoot (S : Set ℝ) : ℝ := by
  classical
  exact if h : ∃ r ∈ S, ∀ u ∈ S, |r| ≤ |u| then h.choose else 0

private theorem closestRoot_eq {S : Set ℝ} {a d : ℝ} (ha : |a| < d)
    (unique : ∀ r, |r| < d → (r ∈ S ↔ r = a)) : closestRoot S = a := by
  have h : ∃ r ∈ S, ∀ u ∈ S, |r| ≤ |u| := by
    refine ⟨a,(unique a ha).mpr rfl,fun u hu => ?_⟩
    by_cases e : |u| < d
    · exact le_of_eq (congrArg abs ((unique u e).mp hu).symm)
    exact ha.le.trans (le_of_not_gt e)
  rw [closestRoot,dite_eq_left h]
  exact (unique _ ((h.choose_spec.2 a ((unique a ha).mpr rfl)).trans_lt ha)).mp h.choose_spec.1

def closestHeight (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (q : Plane) (s : ℝ) : ℝ :=
  closestRoot {r | i.tube (r,q) ∈ Φ s '' range i.toTestFace.map}

theorem closest_descends (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (s : ℝ) :
    i.Descends (fun q => i.closestHeight Φ q s) := by
  intro p q eq
  obtain ⟨m,n,h⟩ := i.emb.injective p q eq
  let v : Plane := (2*π*m,2*π*n)
  have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  change q = p + v at h
  rw [h]
  simp only [closestHeight,tube,ray,per,i.per v per]

theorem closest_local (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ) (q : Plane) :
    ContDiffAt ℝ 1 (Function.uncurry (i.closestHeight Φ)) (q,0) ∧
      i.closestHeight Φ q 0 = 0 ∧ ∀ᶠ p : (Plane × ℝ) × ℝ in 𝓝 ((q,0),0),
        i.tube (p.2,p.1.1) ∈ Φ p.1.2 '' range i.toTestFace.map ↔
          p.2 = i.closestHeight Φ p.1.1 p.1.2 := by
  obtain ⟨f,cf,z,ev⟩ := i.local_height h q
  have same : Function.uncurry (i.closestHeight Φ) =ᶠ[𝓝 (q,0)] f := by
    rw [nhds_prod_eq] at ev
    obtain ⟨U,hu,V,hv,inc⟩ := Filter.mem_prod_iff.mp ev
    obtain ⟨d,pd,vd⟩ := Metric.mem_nhds_iff.mp hv
    have near : ∀ᶠ p in 𝓝 (q,(0:ℝ)), |f p| < d :=
      cf.continuousAt.abs.eventually (gt_mem_nhds (by simpa [z]))
    filter_upwards [hu,near] with p hp hfp
    apply closestRoot_eq hfp
    intro r hr
    exact inc (show (p,r) ∈ U ×ˢ V from ⟨hp,vd (by simpa [mem_ball,Real.dist_eq] using hr)⟩)
  refine ⟨cf.congr_of_eventuallyEq same,same.self_of_nhds.trans z,?_⟩
  filter_upwards [ev,continuousAt_fst.eventually same] with p hp he
  exact hp.trans (iff_of_eq (congrArg (p.2 = ·) he.symm))

end CurvedFace

end PlasmaLean.Circular.Construction.Flow.Persist
