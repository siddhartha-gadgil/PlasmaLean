/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTangentFlux

/-! # Simultaneous physical curl and normal flux identities -/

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

theorem graph_stack_flux (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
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
          ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
            (∫ x in Ψ '' core i.R i.z, ⟪fieldCurl A x,transported Ψ a.val x⟫) =
              -J₁.pair (covector Ψ A) ∧
            (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪fieldCurl A x,transported Ψ b.val x⟫) =
              J₂.pair (covector Ψ A) - J₃.pair (covector Ψ A) ∧
            (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ c.val x⟫) =
              J₄.pair (covector Ψ A)) ∧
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
    graph_stack_transport i o hs pi po dom oi oo nest inside cf cg ch vf vg vh fi gi go ho
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,?_⟩
  obtain ⟨rf,rg,rh⟩ := stack_no_flux i o dom oi oo nest cf.localRegular cg.localRegular
    ch.localRegular vf vg vh fi gi go ho
  obtain ⟨M,_,em⟩ := graph_metric D cp (c.of_le (by norm_num)) fix
  filter_upwards [ev,em,graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex mx ox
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
  have ss : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
    closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff dom.oi)
  exact ⟨rf.transport D cf.localRegular Subset.rfl dom.oi.measurableSet e p inv mx fx hu,
    rg.transport D cg.localRegular ss (dom.oo.measurableSet.diff dom.oi.measurableSet) e p inv mx fx hv,
    rh.transport D ch.localRegular (closure_minimal Subset.rfl dom.oo.isClosed_compl)
      dom.oo.measurableSet.compl e p inv mx fx hw,ex.1 Ψ e u v w hu hv hw⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
