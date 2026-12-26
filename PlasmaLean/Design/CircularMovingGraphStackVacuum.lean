/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceCurl

/-! # Physical weak vacuum identities for the three total fields -/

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
open AmbientShift
open scoped ContDiff

def fullPair {i : CurvedFace} (J : BoundaryCurrent 9 i) (B A : Space → Space) :=
  faceCurl i B A + J.pair A

theorem graph_stack_vacuum (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ShiftEnergy i o s D L ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y) ∧
      CollarH1 D (core i.R i.z) F i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G o ∧
      CollarH1 D (core o.R o.z)ᶜ H o ∧
      CollarH2 D (core i.R i.z) F i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G o 4 ∧
      CollarH2 D (core o.R o.z)ᶜ H o 4 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), (∀ (Ψ : Space ≃ₜ Space),
        (∀ y, Ψ y = y + D x y) → ∀ a b c,
        WeakCorrection D (core i.R i.z) F x a →
        WeakCorrection D (core o.R o.z \ core i.R i.z) G x b →
        WeakCorrection D (core o.R o.z)ᶜ H x c →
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
              fullPair J₄ H (covector Ψ A)) ∧
        ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_flux i o hs pi po dom oi oo nest inside cf cg ch vf vg vh fi gi go ho
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,?_⟩
  filter_upwards [ev,graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex ox
  refine ⟨?_,ex.2⟩
  intro Ψ e u v w hu hv hw
  have eq : ⇑Ψ = fun y => y + D x y := funext e
  have reg : ContDiff ℝ 3 Ψ := by
    rw [eq]
    exact contDiff_id.add ((c.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 15)).comp
      (contDiff_const.prodMk contDiff_id))
  have inv : ∀ y, (fderiv ℝ Ψ y).IsInvertible := by
    rw [eq]
    exact fun y => (ox y).1
  have p := reg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have fx (y) (hy : y ∉ interior K) := fix x y (fun m => hy (sub m))
  have pos : ∀ y, 0 < (fderiv ℝ Ψ y).det := by
    rw [eq]
    exact fun y => (ox y).2
  obtain ⟨nf,ng,nh,J₁,J₂,J₃,J₄,h⟩ := ex.1 Ψ e u v w hu hv hw
  refine ⟨nf,ng,nh,J₁,J₂,J₃,J₄,?_⟩
  intro A ca ka sa
  have sp : tsupport (covector Ψ A) ⊆ interior K := by
    have h' : tsupport (covector Ψ A) ⊆ Ψ ⁻¹' tsupport A := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage Ψ.continuous)
      intro y hy
      apply subset_tsupport
      exact fun he => hy (by simp [covector,show A (Ψ y) = 0 from he])
    intro y hy
    by_contra m
    have l : Ψ y ∈ interior K := sa (h' hy)
    rw [e,fx y m,add_zero] at l
    exact m l
  have cs := covector_smooth (n := 2) reg ca
  have ks := covector_compact Ψ ka
  obtain ⟨f₁,f₂,f₃⟩ := stack_reference_curl i o dom oi oo nest cf.localRegular cg.localRegular
    ch.localRegular vf vg vh cs ks sp
  obtain ⟨g₁,g₂,g₃⟩ := h A ca ka
  have tr {E : Set Space} (me : MeasurableSet E) :=
    curl_transport p inv pos me (ca.of_le (by norm_num))
  have mi := dom.oi.measurableSet
  have mg := dom.oo.measurableSet.diff mi
  have mo := dom.oo.measurableSet.compl
  rw [tr mi] at g₁
  rw [tr mg] at g₂
  rw [tr mo] at g₃
  rw [tr mi,tr mg,tr mo,cf.localRegular.curl_sum isClosed_closure subset_closure mi cs ks sp,
    cg.localRegular.curl_sum (isClosed_closure.sdiff dom.oi)
      (U := core o.R o.z \ core i.R i.z) (fun _ h => ⟨subset_closure h.1,h.2⟩) mg cs ks sp,
    ch.localRegular.curl_sum dom.oo.isClosed_compl Subset.rfl mo cs ks sp,
    f₁,f₂,f₃,g₁,g₂,g₃]
  unfold fullPair
  exact ⟨by ring,by ring,rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
