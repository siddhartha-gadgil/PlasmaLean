/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionKinetic

/-! # Continuous histories give the fixed-cell comparison without a displacement bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Chain

open Endpoint

def Linked (D : Set Space) (F G : Space → Space) := Relation.EqvGen (Step D) F G

/-- Any two sufficiently close smooth self-maps are joined. The
comparison takes place inside the cell after a common inward push. -/
theorem threshold (r : Retreat D) (cp : IsCompact (closure D)) :
    ∃ δ > (0:ℝ), ∀ F G : Space → Space, ContDiff ℝ 2 F → ContDiff ℝ 2 G →
      MapsTo F D D → MapsTo G D D → (∀ x ∈ D, dist (G x) (F x) ≤ δ) → Linked D F G := by
  obtain ⟨R,c,zero,stays,inside⟩ := r
  let L := fun x => R (1,x)
  have cl : ContDiff ℝ 2 L := c.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨δ,pδ,thick⟩ := cp.exists_cthickening_subset_open
    (isOpen_interior.preimage cl.continuous) (fun x hx => inside x hx)
  refine ⟨δ,pδ,?_⟩
  intro F G a b u v h
  have side (X : Space → Space) (e : ContDiff ℝ 2 X) (m : MapsTo X D D) :
      Step D X (L ∘ X) :=
    ⟨fun p => R (p.1,X p.2),c.comp (contDiff_fst.prodMk (e.comp contDiff_snd)),
      funext fun _ => zero _,rfl,fun t ht _ hx => stays t ht _ (m hx)⟩
  have mid : Step D (L ∘ F) (L ∘ G) := by
    let Q := fun p : ℝ × Space => F p.2 + p.1 • (G p.2 - F p.2)
    have cq : ContDiff ℝ 2 Q := (a.comp contDiff_snd).add (contDiff_fst.smul
      ((b.comp contDiff_snd).sub (a.comp contDiff_snd)))
    refine ⟨L ∘ Q,cl.comp cq,by simp [Q,Function.comp_def],by simp [Q,Function.comp_def],?_⟩
    intro t ht x hx
    apply interior_subset
    apply thick
    refine mem_cthickening_of_dist_le _ (F x) _ _ (subset_closure (u hx)) ?_
    simp only [Q,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    rw [← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (h _ hx)
  exact .trans _ _ _ (.rel _ _ (side F a u))
    (.trans _ _ _ (.rel _ _ mid) (.symm _ _ (.rel _ _ (side G b v))))

theorem continuous_path (r : Retreat D) (cp : IsCompact (closure D))
    {T : ℝ → Space → Space} (c : ContinuousOn (Function.uncurry T) (I ×ˢ closure D))
    (sm : ∀ s ∈ I, ContDiff ℝ 2 (T s)) (inD : ∀ s ∈ I, MapsTo (T s) D D)
    (ki : IsCompact I) (connected : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    Linked D (T s) (T t) := by
  obtain ⟨δ,pδ,next⟩ := threshold r cp
  obtain ⟨ε,pε,near⟩ := Metric.uniformContinuousOn_iff.mp
    ((ki.prod cp).uniformContinuousOn_of_continuous c) δ pδ
  refine connected.induction₂ (fun x y => Linked D (T x) (T y)) ?_
    (fun _ _ _ _ _ _ a b => .trans _ _ _ a b)
    (fun _ _ _ _ a => .symm _ _ a) hs ht
  intro x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pε),self_mem_nhdsWithin]
    with y hy hy'
  apply next _ _ (sm _ hx) (sm _ hy') (inD _ hx) (inD _ hy')
  intro z hz
  exact (near (y,z) ⟨hy',subset_closure hz⟩ (x,z) ⟨hx,subset_closure hz⟩
    (by simpa [Prod.dist_eq] using Metric.mem_ball.mp hy)).le

end Chain

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
