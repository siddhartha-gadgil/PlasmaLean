/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalVector
public import PlasmaLean.Design.CircularMovingGraphWindowIntegral

/-! # One-sided classical representatives for the three physical fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}
variable {S Ω : Set Space} {Y : Space → Space}

variable {i o : CurvedFace} {a b : Space → ℝ} {load : (Space → ℝ) → ℝ}

theorem MovedMatch.localize (h : MovedMatch Ψ i b load)
    (e : ∀ x ∈ range (movedPoint Ψ i), a =ᶠ[𝓝 x] b) : MovedMatch Ψ i a load := by
  have dg (x) (hx : a =ᶠ[𝓝 x] b) : gradient a x = gradient b x := by
    simp only [_root_.gradient,hx.fderiv_eq]
  have d (x) (hx : a =ᶠ[𝓝 x] b) : fieldDiv (gradient a) x = fieldDiv (gradient b) x := by
    have eq : gradient a =ᶠ[𝓝 x] gradient b := hx.eventually_nhds.mono dg
    rw [fieldDiv,fieldDiv,eq.fderiv_eq]
  constructor
  · intro x hx
    have eq : fieldDiv (gradient a) =ᶠ[𝓝 x] fieldDiv (gradient b) :=
      (e x hx).eventually_nhds.mono d
    rw [eq.self_of_nhds,eq.fderiv_eq,(show fderiv ℝ (fieldDiv (gradient a)) =ᶠ[𝓝 x]
      fderiv ℝ (fieldDiv (gradient b)) from eq.eventually_nhds.mono fun y h => (show fieldDiv (gradient a) =ᶠ[𝓝 y] fieldDiv (gradient b) from h).fderiv_eq).fderiv_eq]
    exact h.flat x hx
  · intro φ c
    rw [h.pair φ c,movedGreen,movedGreen,movedFlux,movedFlux]
    apply integral_congr_ae
    filter_upwards with q
    have eq := e _ (mem_range_self q)
    have a₀ := eq.self_of_nhds
    have a₁ := dg _ eq
    unfold movedPoint at a₀ a₁
    simp only [SmoothBoundary.flux,fluxPull,greenVector,a₀,a₁]


def WeakStack (Ψ : Space ≃ₜ Space) (i o : CurvedFace) (K : Set Space)
    (F G H : Space → Space) (a : gradientSpace (core i.R i.z))
    (b : gradientSpace (core o.R o.z \ core i.R i.z))
    (c : gradientSpace (core o.R o.z)ᶜ) : Prop :=
  NoFlux (Ψ '' core i.R i.z) (interior K) (transported Ψ (F + a.val)) ∧
  NoFlux (Ψ '' (core o.R o.z \ core i.R i.z)) (interior K) (transported Ψ (G + b.val)) ∧
  NoFlux (Ψ '' (core o.R o.z)ᶜ) (interior K) (transported Ψ (H + c.val)) ∧
  ∃ (J₁ J₂ : BoundaryCurrent 9 i) (J₃ J₄ : BoundaryCurrent 9 o),
    ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A → tsupport A ⊆ interior K →
      (∫ x in Ψ '' core i.R i.z, ⟪fieldCurl A x,transported Ψ (F + a.val) x⟫) =
        -fullPair J₁ F (covector Ψ A) ∧
      (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪fieldCurl A x,transported Ψ (G + b.val) x⟫) =
        fullPair J₂ G (covector Ψ A) - fullPair J₃ G (covector Ψ A) ∧
      (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ (H + c.val) x⟫) =
        fullPair J₄ H (covector Ψ A)

theorem RegularMove.recover_sides (h : RegularMove Ψ) (i o : CurvedFace)
    {U V : Set Space} (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    (fix : ∀ x, x ∉ interior K → Ψ x = x)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    {a : gradientSpace (core i.R i.z)} {b : gradientSpace (core o.R o.z \ core i.R i.z)}
    {c : gradientSpace (core o.R o.z)ᶜ} (w : WeakStack Ψ i o K F G H a b c)
    (cp : IsCompact S) (op : IsOpen Ω) (inc : S ⊆ Ω)
    (co : IsCompact (closure Ω)) (sk : closure Ω ⊆ interior K) :
    Recovered (Ψ '' core i.R i.z) S (transported Ψ (F + a.val)) ∧
    Recovered (Ψ '' (core o.R o.z \ core i.R i.z)) S (transported Ψ (G + b.val)) ∧
    Recovered (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (H + c.val)) := by
  obtain ⟨nf,ng,nh,I,J,M,N,data⟩ := w
  have mi := dom.oi.measurableSet
  have ms := dom.oo.measurableSet.diff mi
  have mo := dom.oo.measurableSet.compl
  have li := h.window_integrable mi cf.localRegular isClosed_closure subset_closure fix op co sk a
  have ls := h.window_integrable ms cg.localRegular (isClosed_closure.sdiff dom.oi)
    (fun _ m => ⟨subset_closure m.1,m.2⟩) fix op co sk b
  have lo := h.window_integrable mo ch.localRegular dom.oo.isClosed_compl Subset.rfl fix op co sk c
  have si := subset_closure.trans sk
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have ei : range i.toTestFace.map ⊆ (core i.R i.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  have eo : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  have base := nest (subset_closure axis)
  have ai := ri.trans (nest.trans (subset_closure.trans inside))
  have ao := ro.trans inside
  have f₁ := cf.on_face i (subset_inter ri ai)
  have f₂ := cg.on_face i (fun _ m => ⟨⟨subset_closure (nest (ri m)),ei m⟩,ai m⟩)
  have f₃ := cg.on_face o (fun _ m => ⟨⟨ro m,fun h => eo m (nest (subset_closure h))⟩,ao m⟩)
  have f₄ := ch.on_face o (subset_inter eo ao)
  have fr (j : CurvedFace) : range (movedPoint Ψ j) = Ψ '' range j.toTestFace.map :=
    range_comp Ψ j.toTestFace.map
  have fi : frontier (Ψ '' core i.R i.z) ⊆ range (movedPoint Ψ i) := by
    rw [← Ψ.image_frontier,fr]
    exact image_mono (frontier_core oi)
  have fs : frontier (Ψ '' (core o.R o.z \ core i.R i.z)) ⊆
      range (movedPoint Ψ i) ∪ range (movedPoint Ψ o) := by
    rw [← Ψ.image_frontier,fr,fr,← image_union]
    exact image_mono (frontier_shell oi oo)
  have fo : frontier (Ψ '' (core o.R o.z)ᶜ) ⊆ range (movedPoint Ψ o) := by
    rw [← Ψ.image_frontier,fr]
    exact image_mono (frontier_exterior oo)
  have cl (j : CurvedFace) : IsClosed (range (movedPoint Ψ j)) := by
    rw [fr]
    exact (j.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous).isClosed
  have sep : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
    rw [fr,fr]
    apply Disjoint.image _ Ψ.injective.injOn (subset_univ _) (subset_univ _)
    exact disjoint_left.mpr fun _ m n => eo n (nest (ri m))
  refine ⟨recover_vector cp op inc (Ψ.measurableEmbedding.measurableSet_image' mi) li ?_,
    recover_vector cp op inc (Ψ.measurableEmbedding.measurableSet_image' ms) ls ?_,
    recover_vector cp op inc (Ψ.measurableEmbedding.measurableSet_image' mo) lo ?_⟩
  · intro e
    obtain ⟨u,d,k,_,m⟩ := h.current_match i oi axis dom.ci I f₁ e isClosed_empty (empty_disjoint _)
    refine ⟨u,d,k,fun x hx => m.flat x (fi hx),?_⟩
    intro φ cφ kφ s
    obtain ⟨⟨r,t,z⟩,eq⟩ := local_split op li nf si e cφ kφ s
    rw [eq,(data _ r t z).1,h.green_core i oi axis dom.ci (d.of_le (by norm_num)) k cφ kφ,
      m.pair φ (cφ.of_le (by norm_num))]
  · intro e
    obtain ⟨u,d,k,du,g⟩ := h.current_match i oi axis dom.ci J f₂ e (cl o) sep.symm
    obtain ⟨v,r,l,dv,j⟩ := h.current_match o oo base dom.co M f₃ e (cl i) sep
    have f := g.localize (a := u+v) (by
      intro x hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp dv hx)] with y hy
      simp [hy])
    have z := j.localize (a := u+v) (by
      intro x hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp du hx)] with y hy
      simp [hy])
    refine ⟨u+v,d.add r,k.add l,fun x hx => (fs hx).elim (f.flat x) (z.flat x),?_⟩
    intro φ cφ kφ s
    obtain ⟨⟨r',t,z'⟩,eq⟩ := local_split op ls ng si e cφ kφ s
    rw [eq,(data _ r' t z').2.1,h.green_shell i o oi oo dom.ci dom.co axis nest
      (show ContDiff ℝ 3 (u+v) from (d.add r).of_le (by norm_num)) (k.add l) cφ kφ,
      f.pair φ (cφ.of_le (by norm_num)),z.pair φ (cφ.of_le (by norm_num))]
  · intro e
    obtain ⟨u,d,k,_,m⟩ := h.current_match o oo base dom.co N f₄ e isClosed_empty (empty_disjoint _)
    refine ⟨u,d,k,fun x hx => m.flat x (fo hx),?_⟩
    intro φ cφ kφ s
    obtain ⟨⟨r,t,z⟩,eq⟩ := local_split op lo nh si e cφ kφ s
    rw [eq,(data _ r t z).2.2,h.green_exterior o oo base dom.co (d.of_le (by norm_num)) k cφ kφ,
      m.pair φ (cφ.of_le (by norm_num))]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
