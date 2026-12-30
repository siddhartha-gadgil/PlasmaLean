/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditBoundary

/-! # Surjectivity onto every pair of half-order normal traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

private theorem surface_eq {f g : Label} (c : Continuous f) (d : Continuous g) (e : f = g) :
    surface c = surface d := by subst g; rfl

private theorem match_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} {l : Filter ι} [l.NeBot] {x : ι → E} {y : E}
    (a : ∀ T : E →L[ℝ] ℝ, Tendsto (T ∘ x) l (𝓝 (T y)))
    (P : E →L[ℝ] Surface) {f : Surface} (b : Tendsto (P ∘ x) l (𝓝 f)) :
    P y = f := by
  apply ext_inner_left ℝ
  intro z
  exact tendsto_nhds_unique (a ((innerSL ℝ z).comp P)) ((innerSL ℝ z).continuous.tendsto _ |>.comp b)

variable (k : Labels u s)

/-- Lifting into the actual shifted form domain, with a constant independent
of both traces. Weak compactness gives simultaneous exact traces. -/
theorem right_inverse_bound (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f g : Surface, Half i f → Half o g →
      ∃ x : s.V, k.f x = f ∧ k.g x = g ∧ ‖x‖^2 ≤ L*(i.loadHalf f + o.loadHalf g) := by
  obtain ⟨L,pL,t⟩ := finite_bound u s pm pp pq pg hr hs
  refine ⟨L,pL,?_⟩
  intro f g hf hg
  choose a i₁ i₂ c using t f g hf hg
  let M := L*(i.loadHalf f + o.loadHalf g)
  have b : ∀ᶠ S : Finset FaceMode in atTop, ‖s.i (a S)‖ ≤ √M :=
    Eventually.of_forall fun S => Real.le_sqrt_of_sq_le (c S)
  obtain ⟨x,hx,l,hn,h,t⟩ := bounded_cluster b
  refine ⟨x,match_limit t k.f ?_,match_limit t k.g ?_,?_⟩
  · refine ((approximation i f).mono_left h).congr' (Eventually.of_forall fun S => ?_)
    rw [Function.comp_apply,k.inner]
    exact surface_eq _ _ (i₁ S).symm
  · refine ((approximation o g).mono_left h).congr' (Eventually.of_forall fun S => ?_)
    rw [Function.comp_apply,k.outer]
    exact surface_eq _ _ (i₂ S).symm
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq
    (Real.sq_sqrt (mul_nonneg pL (add_nonneg (i.loadHalf_nonneg _) (o.loadHalf_nonneg _))))

theorem trace_range (r : Normal u s) (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    range (fun x => (k.f x,k.g x)) =
      {z : Surface × Surface | WallL2.Half i z.1 ∧ WallL2.Half o z.2} := by
  ext ⟨f,g⟩
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have b := fourier u s r k x
    exact ⟨half_iff.mp (summable_coeff (r.h x) i (fun m => (b m).1)),
      half_iff.mp (summable_coeff (r.g x) o (fun m => (b m).2))⟩
  rintro ⟨hf,hg⟩
  obtain ⟨_,_,a⟩ := right_inverse_bound u s k pm pp pq pg hr hs
  obtain ⟨x,d,e,_⟩ := a f g (half_iff.mpr hf) (half_iff.mpr hg)
  exact ⟨x,Prod.ext d e⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
