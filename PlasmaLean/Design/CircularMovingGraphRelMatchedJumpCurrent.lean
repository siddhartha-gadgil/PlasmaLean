/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedTelescope

/-! # The signed curl jump is the surface current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
namespace Mollifier
variable {I O : Set Space} {x : Space} {r R M : ℝ}
  {Y V : Space → Space} {μ : Measure Space}
open scoped Classical
variable {A B C : Space → Space} {ψ : Space → ℝ}
variable {i : Surface I} {o : Surface O} {f g : Space → ℝ}

/-- `gradient d` is inward, and the jump is the inner trace minus the
outer trace. Reversing both conventions gives the outward-normal formula. -/
def jump (d : Space → ℝ) (A B : Space → Space) (x : Space) :=
  cross (gradient d x) (A x - B x)

theorem jump_continuous (l : Level i f) (a : Continuous A) (b : Continuous B) :
    Continuous (jump f A B) :=
  (crossBilinear.continuous.comp l.normal_continuous).clm_apply (a.sub b)

theorem jump_sign (e n a b : Space) (t : ℝ) :
    -⟪t • cross e a - t • cross e b,n⟫ = t * ⟪e,cross n (a-b)⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,cross,crossProduct]
  ring

theorem jump_work (l : Level i f) (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B)
    (p : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) (e : Space)
    (u : VectorGauss i f) (m : V =ᵐ[areaMeasure i] jump f A B) :
    Integrable (fun y => ψ y * ⟪e,V y⟫) (areaMeasure i) ∧
    (∫ y in I, fieldDiv (test e ψ A - test e ψ B) y) =
      ∫ y, ψ y * ⟪e,V y⟫ ∂areaMeasure i := by
  constructor
  · have t : Continuous (fun y => ψ y * ⟪e,jump f A B y⟫) :=
      p.continuous.mul (continuous_const.inner (jump_continuous l a.continuous b.continuous))
    apply (t.integrable_of_hasCompactSupport k.mul_right).congr
    filter_upwards [m] with y hy
    rw [hy]
  erw [u _ ((test_smooth a p e).sub (test_smooth b p e)),← integral_neg]
  apply integral_congr_ae
  filter_upwards [m] with y hy
  rw [hy]
  exact jump_sign e (gradient f y) (A y) (B y) (ψ y)

def both (i : Surface I) (o : Surface O) := areaMeasure i + areaMeasure o

instance both_finite (i : Surface I) (o : Surface O) : IsFiniteMeasure (both i o) := by
  unfold both
  infer_instance

def twoJumps (I : Set Space) (f g : Space → ℝ) (A B C : Space → Space) :=
  (frontier I).piecewise (jump f A B) (jump g B C)

theorem Parts.ampere (h : Parts I O Y A B C) (z : closure I ⊆ O)
    (m : Level i f) (n : Level o g) (a : VectorGauss i f) (b : VectorGauss o g) :
    Ampere Y (both i o) (twoJumps I f g A B C) := by
  intro ψ p k e
  have x : twoJumps I f g A B C =ᵐ[areaMeasure i] jump f A B :=
    m.support.mono fun _ t => piecewise_eq_of_mem _ _ _ t
  have y : twoJumps I f g A B C =ᵐ[areaMeasure o] jump g B C :=
    n.support.mono fun t ht => piecewise_eq_of_notMem _ _ _ (fun u =>
      ht.2 (h.outer.interior_eq.symm ▸ z (frontier_subset_closure u)))
  obtain ⟨r,v⟩ := jump_work m h.a h.b p k e a x
  obtain ⟨s,w⟩ := jump_work n h.b h.c p k e b y
  rw [h.telescope p k e,v,w,both,integral_add_measure r s]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
