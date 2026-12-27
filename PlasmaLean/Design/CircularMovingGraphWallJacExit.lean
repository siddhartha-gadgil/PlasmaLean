/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallJac

/-! # Change of variables on measurable pieces of the first exit chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- A chart piece for which the backward arrival is the first exit. -/
structure ModalFlow.FirstPiece (F : ModalFlow B ψ m q) (z : V) (K : ℝ × ℝ → Space)
    (U : Set Space) (S : Set PhasePoint) : Prop where
  chart : ∀ p ∈ S, ∀ r ∈ S, K (p.1 0,p.1 1) = K (r.1 0,r.1 1) →
    (p.1 0,p.1 1) = (r.1 0,r.1 1)
  pos : ∀ p ∈ S, 0 ≤ p.1 2
  wall : ∀ p ∈ S, K (p.1 0,p.1 1) ∉ U
  inside : ∀ p ∈ S, ∀ a ∈ Ico 0 (p.1 2), (F.run z a (F.fromWall z K p)).1 ∈ U

variable {F : ModalFlow B ψ m q} {z : V} {K : ℝ × ℝ → Space} {U : Set Space} {S : Set PhasePoint}

/-- Injectivity uses the first hit, even if the extended path later reenters. -/
theorem ModalFlow.FirstPiece.inj (h : F.FirstPiece z K U S) :
    InjOn (F.fromWall z K) S := by
  have hit (p : PhasePoint) :
      F.run z (p.1 2) (F.fromWall z K p) = (K (p.1 0,p.1 1),p.2) := by
    simpa [ModalFlow.fromWall] using F.inverse z (-(p.1 2)) (K (p.1 0,p.1 1),p.2)
  have le (p) (hp : p ∈ S) (r) (hr : r ∈ S) (e : F.fromWall z K p = F.fromWall z K r) :
      r.1 2 ≤ p.1 2 := by
    by_contra! lt
    have b := h.inside r hr _ ⟨h.pos p hp,lt⟩
    rw [← e,hit] at b
    exact h.wall p hp b
  intro p hp r hr e
  have t := le_antisymm (le r hr p hp e.symm) (le p hp r hr e)
  have a := hit p
  rw [t,e,hit] at a
  have b := h.chart p hp r hr (congrArg Prod.fst a.symm)
  have av := congrArg Prod.snd a.symm
  refine Prod.ext ?_ av
  ext i
  fin_cases i
  · exact congrArg Prod.fst b
  · exact congrArg Prod.snd b
  · exact t

/-- First-exit density in Euclidean chart coordinates, including surface area. -/
theorem ModalFlow.FirstPiece.change (h : F.FirstPiece z K U S) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (dk : Differentiable ℝ K) (ms : MeasurableSet S)
    (g : PhasePoint → ENNReal) :
    ∫⁻ x in F.fromWall z K '' S, g x ∂((volume : Measure Space).prod volume) =
      ∫⁻ p in S, ENNReal.ofReal |⟪cross (fderiv ℝ K (p.1 0,p.1 1) (1,0))
        (fderiv ℝ K (p.1 0,p.1 1) (0,1)),p.2⟫| * g (F.fromWall z K p)
          ∂((volume : Measure Space).prod volume) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul _ ms
    (fun p _ => (F.fromWall_diff z dk p).hasFDerivAt.hasFDerivWithinAt) h.inj]
  simp only [F.fromWall_det c s z dk,abs_neg]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
