/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFamily

/-! # A ten-second smoothed reaction pulse without auxiliary sources -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)


def inactive : ℝ → Rel.Mild.Cell → Rel.Mild.Cell := fun _ _ => 0

def no_aux (q : Fin 6 → ℝ) : SourceTerm q 0 0 0 inactive where
  K := 0
  joint := continuous_const
  lip _ := LipschitzWith.const _
  zero _ := rfl
  shift := le_rfl
  growth := le_rfl
  box _ := by
    intro M u _
    filter_upwards [Lp.coeFn_zero ℝ 1 Rel.Flight.Species.μ] with y e
    simp only [inactive,e,Pi.zero_apply,zero_mul,zero_add,mem_Icc,le_refl,and_self]
  fuel _ _ := by
    filter_upwards [Lp.coeFn_zero ℝ 1 Rel.Flight.Species.μ] with y e _
    simp only [inactive,e,Pi.zero_apply,zero_mul,le_refl]
  charged _ _ := by
    rw [zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 Rel.Flight.Species.μ] with y e
    rw [inactive,e,Pi.zero_apply,zero_mul]
  reach _ _ _ _ _ := by
    filter_upwards [Lp.coeFn_zero ℝ 1 Rel.Flight.Species.μ] with y e _
    exact e

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {a : Preparation} {c e d : ℝ} {H : Space → Space} {x : Zone a c 1} {y : Zone a c 0.9}
  {v : TraceVacuum l j A B D E}

/-- A concrete specialization of the regularized existence assertion.
The reaction multiplier is arbitrary and positive. Electron cooling
and fast helium transfer are absent in this specialization. -/
theorem SmoothedBurn.full (h : SmoothedBurn x y v H e d)
    (hc : c ∈ Icc (52000:ℝ) 52002) {q : ℝ} (hq : 0 < q) :
    ∃ (b : Parameters) (P₀ R N P : ℝ), b.c = c ∧ b.q = q ∧ 0 < b.A ∧
    0 < P₀ ∧ 0 < R ∧ P₀ ≤ P ∧
    ∃ s : Source (charges e) 10 (b.loss+0) b.A N P
      (combined b (Activation.full 1) inactive), ∀ L, 0 < L → ∃ w u₀,
      Initialized v H x y e d b.A P₀ R L w u₀ ∧
      Runs s (by norm_num) (H ∘ Dilation.back L) (L*R) w u₀ := by
  obtain ⟨M,P₀,R,pm,pp,pr,g⟩ := h
  let b : Parameters := ⟨c,q,M,hc,hq.le,pm.le⟩
  obtain ⟨N,P,i,w⟩ := g b rfl rfl (Activation.full 1) 0 0 0 inactive
    (no_aux _) 10 (by norm_num)
  exact ⟨b,P₀,R,N,P,rfl,rfl,pm,pp,pr,i,w⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
